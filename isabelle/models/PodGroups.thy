(* Pod groups in qed8s (src/models/groups.rs): D12, O13. A pod group is one VM that holds
   several pods of one owner; the platform can start and stop the whole VM, not one pod in it.
   One PodGroup object of OWNER, two Pod objects, one volume of OTHER and OTHER's approval.
   The guest kernel may ignore a request to stop one pod; the node VM may stop a group VM. *)

theory PodGroups
  imports Sweep
begin

definition NP :: nat where "NP = 2"      \<comment> \<open>pods\<close>
definition NG :: nat where "NG = 3"      \<comment> \<open>group instances\<close>
definition VMAX :: nat where "VMAX = 1"
definition OWNER :: nat where "OWNER = 0"
definition OTHER :: nat where "OTHER = 1"

record obj_r = owner :: nat  live :: bool  over :: nat
datatype target = TPod nat | TGroup

record ginst_r =
  gver :: nat
  members :: nat
  mver :: "nat list"
  retired :: bool
  started :: bool
  running :: bool
  connected :: bool
  alive :: nat

record state =
  group :: "obj_r option"
  pods :: "obj_r option list"
  approval :: "(target \<times> bool) option"
  ginst :: "ginst_r option list"
  late_start :: bool
  bad_owner :: bool
  bad_join :: bool
  hidden :: bool

record rules =
  owner_check :: bool           \<comment> \<open>a pod must have the group's owner\<close>
  start_checks_members :: bool  \<comment> \<open>a start checks every member, not only the group\<close>
  group_consent :: bool         \<comment> \<open>joining needs an approval for the whole group\<close>
  restart_on_change :: bool     \<comment> \<open>a change of a member replaces the VM\<close>
  add_members :: bool           \<comment> \<open>pods may join a running VM\<close>
  add_rechecks_join :: bool     \<comment> \<open>a pod joining a connected VM needs the approval\<close>

definition spec :: rules where
  "spec = \<lparr>owner_check = True, start_checks_members = True, group_consent = True,
     restart_on_change = True, add_members = False, add_rechecks_join = True\<rparr>"
definition with_add :: rules where "with_add = spec\<lparr>add_members := True\<rparr>"

datatype cmd = CreateGroup | UpdateGroup | DeleteGroup | CreatePod nat nat | UpdatePod nat | DeletePod nat
  | Approve target | Withdraw | CtrlCreate nat | CtrlRetire nat | Start nat | Connect nat | Stop nat
  | AddMember nat nat | RemoveMember nat nat bool

text \<open>O13a-d.\<close>
definition ok :: "state \<Rightarrow> bool" where
  "ok s \<longleftrightarrow> \<not> late_start s \<and> \<not> bad_owner s \<and> \<not> bad_join s \<and> \<not> hidden s"

definition bits :: "nat \<Rightarrow> nat list" where "bits m = filter (has m) [0..<NP]"

definition pod_desired :: "state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "pod_desired s j v = (case (group s, pods s ! j) of (Some g, Some p) \<Rightarrow> live g \<and> live p \<and> over p = v | _ \<Rightarrow> False)"

definition pod_current :: "state \<Rightarrow> nat \<Rightarrow> bool" where
  "pod_current s j = (case pods s ! j of Some p \<Rightarrow> pod_desired s j (over p) | None \<Rightarrow> False)"

definition desired :: "rules \<Rightarrow> state \<Rightarrow> ginst_r \<Rightarrow> bool" where
  "desired r s g \<longleftrightarrow> (case group s of Some o' \<Rightarrow> live o' \<and> over o' = gver g | None \<Rightarrow> False) \<and> \<not> retired g
     \<and> (\<not> start_checks_members r \<or> list_all (\<lambda>j. pod_desired s j (mver g ! j)) (bits (members g)))"

definition joined :: "rules \<Rightarrow> state \<Rightarrow> ginst_r \<Rightarrow> bool" where
  "joined r s g = (case approval s of Some (TGroup, True) \<Rightarrow> True
     | Some (TPod j, True) \<Rightarrow> \<not> group_consent r \<and> has (members g) j | _ \<Rightarrow> False)"

definition approved :: "state \<Rightarrow> nat \<Rightarrow> bool" where
  "approved s j \<longleftrightarrow> approval s = Some (TGroup, True) \<or> approval s = Some (TPod j, True)"

text \<open>The ghost fields, for every pod alive in group instance gi; decision: the platform decided
  to start, connect or add.\<close>
definition ghosts :: "state \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> state" where
  "ghosts s gi decision = (case ginst s ! gi of None \<Rightarrow> s | Some g \<Rightarrow>
     let al = bits (alive g); own = map_option owner (group s) in
     s\<lparr>bad_owner := (bad_owner s \<or> (\<exists>j \<in> set al. map_option owner (pods s ! j) \<noteq> own)),
       hidden := (hidden s \<or> (\<exists>j \<in> set al. \<not> has (members g) j)),
       late_start := (late_start s \<or> (decision \<and> (\<exists>j \<in> set al. \<not> pod_current s j))),
       bad_join := (bad_join s \<or> (decision \<and> connected g \<and> (\<exists>j \<in> set al. \<not> (pod_current s j \<and> approved s j))))\<rparr>)"

definition set_g :: "state \<Rightarrow> nat \<Rightarrow> ginst_r \<Rightarrow> state" where
  "set_g s gi g = s\<lparr>ginst := (ginst s)[gi := Some g]\<rparr>"

definition upd_obj :: "bool \<Rightarrow> obj_r \<Rightarrow> obj_r option" where
  "upd_obj is_update ob = (if is_update then (if over ob \<ge> VMAX then None else Some (ob\<lparr>over := over ob + 1\<rparr>))
     else Some (ob\<lparr>live := False\<rparr>))"

fun step0 :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step0 r s CreateGroup = (if group s \<noteq> None then None else Some (s\<lparr>group := Some \<lparr>owner = OWNER, live = True, over = 0\<rparr>\<rparr>))"
| "step0 r s UpdateGroup = (case group s of Some ob \<Rightarrow> if live ob then map_option (\<lambda>o'. s\<lparr>group := Some o'\<rparr>) (upd_obj True ob) else None | None \<Rightarrow> None)"
| "step0 r s DeleteGroup = (case group s of Some ob \<Rightarrow> if live ob then map_option (\<lambda>o'. s\<lparr>group := Some o'\<rparr>) (upd_obj False ob) else None | None \<Rightarrow> None)"
| "step0 r s (CreatePod j g) = (if pods s ! j \<noteq> None then None else
     (case group s of Some ob \<Rightarrow> if \<not> live ob \<or> (owner_check r \<and> owner ob \<noteq> g) then None
        else Some (s\<lparr>pods := (pods s)[j := Some \<lparr>owner = g, live = True, over = 0\<rparr>]\<rparr>) | None \<Rightarrow> None))"
| "step0 r s (UpdatePod j) = (case pods s ! j of Some p \<Rightarrow> if live p then map_option (\<lambda>p'. s\<lparr>pods := (pods s)[j := Some p']\<rparr>) (upd_obj True p) else None | None \<Rightarrow> None)"
| "step0 r s (DeletePod j) = (case pods s ! j of Some p \<Rightarrow> if live p then map_option (\<lambda>p'. s\<lparr>pods := (pods s)[j := Some p']\<rparr>) (upd_obj False p) else None | None \<Rightarrow> None)"
| "step0 r s (Approve t) = (if approval s \<noteq> None then None else
     if (case t of TPod j \<Rightarrow> (case pods s ! j of Some p \<Rightarrow> \<not> live p | None \<Rightarrow> True) | TGroup \<Rightarrow> False) then None
     else Some (s\<lparr>approval := Some (t, True)\<rparr>))"
| "step0 r s Withdraw = (case approval s of Some (t, True) \<Rightarrow> Some (s\<lparr>approval := Some (t, False)\<rparr>) | _ \<Rightarrow> None)"
| "step0 r s (CtrlCreate m) = (case group s of None \<Rightarrow> None | Some ob \<Rightarrow>
     if \<not> live ob \<or> (\<exists>x \<in> set (ginst s). case x of Some g \<Rightarrow> \<not> retired g | None \<Rightarrow> False)
        \<or> (\<exists>j \<in> set (bits m). case pods s ! j of Some p \<Rightarrow> \<not> live p | None \<Rightarrow> True) then None
     else (case first_none (ginst s) of None \<Rightarrow> None | Some i \<Rightarrow>
       let mv = map (\<lambda>j. if has m j then (case pods s ! j of Some p \<Rightarrow> over p | None \<Rightarrow> 0) else 0) [0..<NP] in
       Some (set_g s i \<lparr>gver = over ob, members = m, mver = mv, retired = False, started = False,
                       running = False, connected = False, alive = 0\<rparr>)))"
| "step0 r s (CtrlRetire gi) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     let group_stale = (case group s of None \<Rightarrow> True | Some ob \<Rightarrow> \<not> live ob \<or> over ob \<noteq> gver g);
         member_stale = (\<exists>j \<in> set (bits (members g)). \<not> pod_desired s j (mver g ! j));
         stopped = (started g \<and> \<not> running g) in
     if retired g \<or> \<not> (group_stale \<or> (restart_on_change r \<and> member_stale) \<or> stopped) then None
     else Some (set_g s gi (g\<lparr>retired := True\<rparr>)))"
| "step0 r s (Start gi) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     if started g \<or> \<not> desired r s g then None
     else Some (ghosts (set_g s gi (g\<lparr>started := True, running := True, alive := members g\<rparr>)) gi True))"
| "step0 r s (Connect gi) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     if \<not> running g \<or> connected g \<or> \<not> desired r s g \<or> \<not> joined r s g then None
     else Some (ghosts (set_g s gi (g\<lparr>connected := True\<rparr>)) gi True))"
| "step0 r s (Stop gi) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     if \<not> running g then None else Some (set_g s gi (g\<lparr>running := False, connected := False, alive := 0\<rparr>)))"
| "step0 r s (AddMember gi j) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     if \<not> running g \<or> has (members g) j then None else
     (case pods s ! j of None \<Rightarrow> None | Some p \<Rightarrow>
       if \<not> live p \<or> \<not> desired r s g \<or> \<not> pod_desired s j (over p) then None else
       let g1 = g\<lparr>members := add (members g) j, mver := (mver g)[j := over p]\<rparr> in
       if connected g1 \<and> add_rechecks_join r \<and> \<not> joined r s g1 then None
       else Some (ghosts (set_g s gi (g1\<lparr>alive := add (alive g1) j\<rparr>)) gi True)))"
| "step0 r s (RemoveMember gi j obeys) = (case ginst s ! gi of None \<Rightarrow> None | Some g \<Rightarrow>
     if \<not> running g \<or> \<not> has (members g) j then None else
     let g1 = g\<lparr>members := del (members g) j\<rparr>; g2 = (if obeys then g1\<lparr>alive := del (alive g1) j\<rparr> else g1) in
     Some (ghosts (set_g s gi g2) gi False))"

text \<open>Forget what no longer matters: retired stopped instances, versions of deleted objects,
  the target of a withdrawn approval.\<close>
definition normal :: "state \<Rightarrow> state" where
  "normal s = s\<lparr>
     ginst := map (map_option (\<lambda>g. if retired g \<and> \<not> running g then \<lparr>gver = 0, members = 0, mver = replicate NP 0,
                 retired = True, started = True, running = False, connected = False, alive = 0\<rparr> else g)) (ginst s),
     pods := map (map_option (\<lambda>o'. if live o' then o' else o'\<lparr>over := 0\<rparr>)) (pods s),
     group := map_option (\<lambda>o'. if live o' then o' else o'\<lparr>over := 0\<rparr>) (group s),
     approval := (case approval s of Some (_, False) \<Rightarrow> Some (TGroup, False) | x \<Rightarrow> x)\<rparr>"

definition step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s c = (case step0 r s c of None \<Rightarrow> None | Some t \<Rightarrow> let t' = normal t in if t' = s then None else Some t')"

definition cmds :: "rules \<Rightarrow> cmd list" where
  "cmds r = [CreateGroup, UpdateGroup, DeleteGroup, Approve TGroup, Withdraw]
     @ concat (map (\<lambda>j. [CreatePod j OWNER, CreatePod j OTHER, UpdatePod j, DeletePod j, Approve (TPod j)]) [0..<NP])
     @ map CtrlCreate [1..<2 ^ NP]
     @ concat (map (\<lambda>g. [CtrlRetire g, Start g, Connect g, Stop g]
          @ concat (map (\<lambda>j. (if add_members r then [AddMember g j] else [])
               @ (if restart_on_change r then [] else [RemoveMember g j True, RemoveMember g j False])) [0..<NP])) [0..<NG])"

definition init :: state where
  "init = \<lparr>group = None, pods = replicate NP None, approval = None, ginst = replicate NG None,
     late_start = False, bad_owner = False, bad_join = False, hidden = False\<rparr>"

section \<open>Keys (not trusted)\<close>

definition dobj :: "obj_r option \<Rightarrow> nat list" where
  "dobj x = (case x of None \<Rightarrow> [0, 0, 0, 0] | Some ob \<Rightarrow> [1, owner ob, dbool (live ob), over ob])"
fun dtarget :: "target \<Rightarrow> nat" where "dtarget TGroup = 0" | "dtarget (TPod j) = j + 1"
definition dginst :: "ginst_r option \<Rightarrow> nat list" where
  "dginst x = (case x of None \<Rightarrow> replicate 10 0 | Some g \<Rightarrow>
     [1, gver g, members g] @ mver g @ map dbool [retired g, started g, running g, connected g] @ [alive g])"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack (dobj (group s) @ concat (map dobj (pods s))
     @ (case approval s of None \<Rightarrow> [0, 0, 0] | Some (t, l) \<Rightarrow> [1, dtarget t, dbool l])
     @ concat (map dginst (ginst s)) @ map dbool [late_start s, bad_owner s, bad_join s, hidden s])"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 49 k; at = dnth d; bl = (\<lambda>i. gbool (at i));
     gobj = (\<lambda>i. if at i = 0 then None else Some \<lparr>owner = at (i+1), live = bl (i+2), over = at (i+3)\<rparr>);
     gg = (\<lambda>i. if at i = 0 then None else Some \<lparr>gver = at (i+1), members = at (i+2), mver = [at (i+3), at (i+4)],
             retired = bl (i+5), started = bl (i+6), running = bl (i+7), connected = bl (i+8), alive = at (i+9)\<rparr>) in
     \<lparr>group = gobj 0, pods = [gobj 4, gobj 8],
      approval = (if at 12 = 0 then None else Some (if at 13 = 0 then TGroup else TPod (at 13 - 1), bl 14)),
      ginst = [gg 15, gg 25, gg 35], late_start = bl 45, bad_owner = bl 46, bad_join = bl 47, hidden = bl 48\<rparr>)"

section \<open>Checks\<close>

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init (cmds r) (step r) dec enc ok"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init (cmds r) (step r) \<Longrightarrow> ok s"
  unfolding inv_def by (rule inv_check_sound)

end
