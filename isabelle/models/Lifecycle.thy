(* The life cycle of a pod in qed8s (src/models/lifecycle.rs): O1, O3 safety, O5, O6, P6.
   One Pod object, its owner and a second owner, the API front end with the log, one
   controller, the scheduler and the node agents of two nodes. The network keeps every signed
   action and may submit it again at any time; the scheduler places instances anywhere; the
   node VM may stop a running instance. Ghost fields record what happened. *)

theory Lifecycle
  imports Sweep
begin

definition NA :: nat where "NA = 3"     \<comment> \<open>action IDs\<close>
definition NI :: nat where "NI = 2"     \<comment> \<open>instance IDs\<close>
definition VMAX :: nat where "VMAX = 2" \<comment> \<open>highest object version\<close>
definition NN :: nat where "NN = 2"     \<comment> \<open>nodes\<close>
definition OWNER :: nat where "OWNER = 0"
definition OTHER :: nat where "OTHER = 1"

datatype op = Create | Update | Delete | Exec nat

record obj_r = owner :: nat  live :: bool  over :: nat
record action_r = signer :: nat  aop :: op  aver :: nat  arun :: nat
record inst_r = iver :: nat  retired :: bool  node :: nat  crashed :: bool
record check_r = cinst :: nat  cok :: bool  ctruth :: bool

record state =
  obj :: "obj_r option"
  signed :: "action_r option list"
  used :: nat
  inst :: "inst_r option list"
  running :: "nat list"
  started :: "nat list"
  delivered :: "nat list"
  check :: "check_r option list"
  cache :: "nat list"
  accepted :: "nat list"
  deliveries :: "nat list"
  starts :: "nat list"
  was_deleted :: bool
  bad_key :: bool
  bad_o5 :: bool
  bad_uncommitted :: bool
  bad_run :: bool
  late_start :: bool

record rules =
  used_check :: bool             \<comment> \<open>O1: an action ID is accepted only once\<close>
  used_check_exec_only :: bool   \<comment> \<open>the used-ID check only for exec\<close>
  version_check :: bool          \<comment> \<open>O1: update and delete only on the current version\<close>
  no_id_reuse :: bool            \<comment> \<open>object IDs are never reused\<close>
  key_check :: bool              \<comment> \<open>O1: update and delete signed by the owner\<close>
  fresh_read :: bool             \<comment> \<open>O5: the node agent reads the committed state\<close>
  new_instance_ids :: bool       \<comment> \<open>each start uses a new instance ID\<close>
  remember_delivered :: bool     \<comment> \<open>P6: delivered requests are remembered\<close>
  exec_committed :: bool         \<comment> \<open>O6: deliver only committed requests\<close>
  conditional_start :: bool      \<comment> \<open>O5: a start is a conditional log entry\<close>

definition spec :: rules where
  "spec = \<lparr>used_check = True, used_check_exec_only = False, version_check = True, no_id_reuse = True,
     key_check = True, fresh_read = True, new_instance_ids = True, remember_delivered = True,
     exec_committed = True, conditional_start = True\<rparr>"

definition old_spec :: rules where "old_spec = spec\<lparr>conditional_start := False\<rparr>"

datatype cmd = Sign nat op | Submit nat | CtrlCreate | CtrlRetire nat | Place nat nat | Begin nat nat
  | Finish nat | Crash nat nat | Deliver nat nat | Refresh nat

definition common_ok :: "state \<Rightarrow> bool" where
  "common_ok s \<longleftrightarrow> list_all (\<lambda>n. n \<le> 1) (accepted s) \<and> list_all (\<lambda>n. n \<le> 1) (deliveries s)
     \<and> \<not> (was_deleted s \<and> (case obj s of Some ob \<Rightarrow> live ob | None \<Rightarrow> False))
     \<and> \<not> bad_key s \<and> \<not> bad_uncommitted s \<and> \<not> bad_run s"

text \<open>O1a-c, O5 (no start unless desired at that moment, design rule 8), O6, P6.\<close>
definition spec_ok :: "state \<Rightarrow> bool" where "spec_ok s \<longleftrightarrow> common_ok s \<and> \<not> late_start s"

text \<open>The old O5: desired when the check began.\<close>
definition old_o5_ok :: "state \<Rightarrow> bool" where "old_o5_ok s \<longleftrightarrow> common_ok s \<and> \<not> bad_o5 s"

definition desired :: "state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "desired s n i = (case (inst s ! i, obj s) of
     (Some p, Some ob) \<Rightarrow> \<not> retired p \<and> node p = n + 1 \<and> live ob \<and> iver p = over ob | _ \<Rightarrow> False)"

definition desired_bits :: "state \<Rightarrow> nat \<Rightarrow> nat" where
  "desired_bits s n = foldl (\<lambda>b i. if desired s n i then add b i else b) 0 [0..<NI]"

definition is_exec :: "op \<Rightarrow> bool" where "is_exec x = (case x of Exec _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition apply_op :: "rules \<Rightarrow> state \<Rightarrow> action_r \<Rightarrow> state option" where
  "apply_op r s a = (case aop a of
     Create \<Rightarrow> (let free = (case obj s of None \<Rightarrow> True | Some ob \<Rightarrow> \<not> no_id_reuse r \<and> \<not> live ob) in
       if free then Some (s\<lparr>obj := Some \<lparr>owner = signer a, live = True, over = 0\<rparr>\<rparr>) else None)
   | Exec i \<Rightarrow> (case obj s of None \<Rightarrow> None | Some ob \<Rightarrow>
       if live ob \<and> inst s ! i \<noteq> None \<and> \<not> (key_check r \<and> signer a \<noteq> owner ob) then Some s else None)
   | _ \<Rightarrow> (case obj s of None \<Rightarrow> None | Some ob \<Rightarrow>
       if \<not> live ob \<or> (version_check r \<and> aver a \<noteq> over ob) \<or> (key_check r \<and> signer a \<noteq> owner ob) then None
       else let s1 = (if signer a \<noteq> owner ob then s\<lparr>bad_key := True\<rparr> else s) in
         if aop a = Update then (if over ob \<ge> VMAX then None else Some (s1\<lparr>obj := Some (ob\<lparr>over := over ob + 1\<rparr>)\<rparr>))
         else Some (s1\<lparr>obj := Some (ob\<lparr>live := False\<rparr>), was_deleted := True\<rparr>)))"

text \<open>SPEC 5.2, accept, for the rules switched on.\<close>
definition submit :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> state option" where
  "submit r s k = (case signed s ! k of None \<Rightarrow> None | Some a \<Rightarrow>
     if used_check r \<and> (\<not> used_check_exec_only r \<or> is_exec (aop a)) \<and> has (used s) k then None
     else map_option (\<lambda>s'. s'\<lparr>used := add (used s) k, accepted := (accepted s)[k := min 2 (accepted s ! k + 1)]\<rparr>)
            (apply_op r s a))"

definition is_running :: "state \<Rightarrow> nat \<Rightarrow> bool" where
  "is_running s i \<longleftrightarrow> (\<exists>n \<in> set [0..<NN]. has (running s ! n) i)"

fun step0 :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step0 r s (Sign g x) = (case first_none (signed s) of None \<Rightarrow> None | Some k \<Rightarrow>
     let v = (case obj s of None \<Rightarrow> 0 | Some ob \<Rightarrow> over ob) in
     (case x of
        Exec i \<Rightarrow> if starts s ! i = 0 \<or> \<not> is_running s i then None
                  else Some (s\<lparr>signed := (signed s)[k := Some \<lparr>signer = g, aop = x, aver = v, arun = starts s ! i\<rparr>]\<rparr>)
      | _ \<Rightarrow> Some (s\<lparr>signed := (signed s)[k := Some \<lparr>signer = g, aop = x, aver = v, arun = 0\<rparr>]\<rparr>)))"
| "step0 r s (Submit k) = submit r s k"
| "step0 r s CtrlCreate = (case obj s of None \<Rightarrow> None | Some ob \<Rightarrow>
     if \<not> live ob \<or> (\<exists>p \<in> set (inst s). case p of Some q \<Rightarrow> \<not> retired q | None \<Rightarrow> False) then None
     else (case first_none (inst s) of None \<Rightarrow> None | Some i \<Rightarrow>
       Some (s\<lparr>inst := (inst s)[i := Some \<lparr>iver = over ob, retired = False, node = 0, crashed = False\<rparr>]\<rparr>)))"
| "step0 r s (CtrlRetire i) = (case inst s ! i of None \<Rightarrow> None | Some p \<Rightarrow>
     let stale = (case obj s of Some ob \<Rightarrow> \<not> live ob \<or> over ob \<noteq> iver p | None \<Rightarrow> True) in
     if retired p \<or> \<not> (stale \<or> crashed p) then None
     else Some (s\<lparr>inst := (inst s)[i := Some (p\<lparr>retired := True\<rparr>)]\<rparr>))"
| "step0 r s (Place i n) = (case inst s ! i of None \<Rightarrow> None | Some p \<Rightarrow>
     if retired p \<or> node p \<noteq> 0 then None else Some (s\<lparr>inst := (inst s)[i := Some (p\<lparr>node := n + 1\<rparr>)]\<rparr>))"
| "step0 r s (Begin n i) = (if check s ! n \<noteq> None \<or> has (running s ! n) i then None
     else (case inst s ! i of None \<Rightarrow> None | Some p \<Rightarrow> if node p \<noteq> n + 1 then None else
       let truth = desired s n i;
           rd = (if fresh_read r then truth else has (cache s ! n) i);
           fresh = (\<not> new_instance_ids r \<or> \<not> has (started s ! n) i) in
       Some (s\<lparr>check := (check s)[n := Some \<lparr>cinst = i, cok = rd \<and> fresh, ctruth = truth\<rparr>]\<rparr>)))"
| "step0 r s (Finish n) = (case check s ! n of None \<Rightarrow> None | Some ch \<Rightarrow>
     let s1 = s\<lparr>check := (check s)[n := None]\<rparr>; i = cinst ch; now = desired s1 n i in
     if cok ch \<and> (\<not> conditional_start r \<or> now) then
       Some (s1\<lparr>running := (running s1)[n := add (running s1 ! n) i], started := (started s1)[n := add (started s1 ! n) i],
               starts := (starts s1)[i := min 2 (starts s1 ! i + 1)],
               bad_o5 := (bad_o5 s1 \<or> \<not> ctruth ch), late_start := (late_start s1 \<or> \<not> now)\<rparr>)
     else Some s1)"
| "step0 r s (Crash n i) = (if \<not> has (running s ! n) i then None else
     (case inst s ! i of None \<Rightarrow> None | Some p \<Rightarrow>
       Some (s\<lparr>running := (running s)[n := del (running s ! n) i], inst := (inst s)[i := Some (p\<lparr>crashed := True\<rparr>)]\<rparr>)))"
| "step0 r s (Deliver n k) = (case signed s ! k of None \<Rightarrow> None | Some a \<Rightarrow>
     (case aop a of Exec i \<Rightarrow>
        let committed = (accepted s ! k > 0) in
        if \<not> has (running s ! n) i \<or> (exec_committed r \<and> \<not> committed)
           \<or> (remember_delivered r \<and> has (delivered s ! n) k) then None
        else Some (s\<lparr>delivered := (delivered s)[n := add (delivered s ! n) k],
                     deliveries := (deliveries s)[k := min 2 (deliveries s ! k + 1)],
                     bad_uncommitted := (bad_uncommitted s \<or> \<not> committed),
                     bad_run := (bad_run s \<or> starts s ! i \<noteq> arun a)\<rparr>)
      | _ \<Rightarrow> None))"
| "step0 r s (Refresh n) = Some (s\<lparr>cache := (cache s)[n := desired_bits s n]\<rparr>)"

text \<open>A command that changes nothing is not a step.\<close>
definition step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s c = (case step0 r s c of Some t \<Rightarrow> if t = s then None else Some t | None \<Rightarrow> None)"

definition cmds :: "rules \<Rightarrow> cmd list" where
  "cmds r = [Sign OWNER Create, Sign OWNER Update, Sign OWNER Delete, Sign OTHER Delete, CtrlCreate]
     @ concat (map (\<lambda>i. [Sign OWNER (Exec i), CtrlRetire i]) [0..<NI])
     @ map Submit [0..<NA]
     @ concat (map (\<lambda>n. [Finish n] @ (if fresh_read r then [] else [Refresh n])
          @ concat (map (\<lambda>i. [Place i n, Begin n i, Crash n i]) [0..<NI])
          @ map (Deliver n) [0..<NA]) [0..<NN])"

definition init :: state where
  "init = \<lparr>obj = None, signed = replicate NA None, used = 0, inst = replicate NI None,
     running = replicate NN 0, started = replicate NN 0, delivered = replicate NN 0,
     check = replicate NN None, cache = replicate NN 0, accepted = replicate NA 0,
     deliveries = replicate NA 0, starts = replicate NI 0, was_deleted = False, bad_key = False,
     bad_o5 = False, bad_uncommitted = False, bad_run = False, late_start = False\<rparr>"

section \<open>Keys (not trusted)\<close>

fun dop :: "op \<Rightarrow> nat" where
  "dop Create = 0" | "dop Update = 1" | "dop Delete = 2" | "dop (Exec i) = 3 + i"
definition gop :: "nat \<Rightarrow> op" where
  "gop d = (if d = 0 then Create else if d = 1 then Update else if d = 2 then Delete else Exec (d - 3))"

definition dobj :: "obj_r option \<Rightarrow> nat list" where
  "dobj x = (case x of None \<Rightarrow> [0, 0, 0, 0] | Some ob \<Rightarrow> [1, owner ob, dbool (live ob), over ob])"
definition dact :: "action_r option \<Rightarrow> nat list" where
  "dact x = (case x of None \<Rightarrow> [0, 0, 0, 0, 0] | Some a \<Rightarrow> [1, signer a, dop (aop a), aver a, arun a])"
definition dinst :: "inst_r option \<Rightarrow> nat list" where
  "dinst x = (case x of None \<Rightarrow> [0, 0, 0, 0, 0] | Some p \<Rightarrow> [1, iver p, dbool (retired p), node p, dbool (crashed p)])"
definition dchk :: "check_r option \<Rightarrow> nat list" where
  "dchk x = (case x of None \<Rightarrow> [0, 0, 0, 0] | Some c \<Rightarrow> [1, cinst c, dbool (cok c), dbool (ctruth c)])"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack (dobj (obj s) @ concat (map dact (signed s)) @ [used s] @ concat (map dinst (inst s))
     @ running s @ started s @ delivered s @ concat (map dchk (check s)) @ cache s
     @ accepted s @ deliveries s @ starts s
     @ map dbool [was_deleted s, bad_key s, bad_o5 s, bad_uncommitted s, bad_run s, late_start s])"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 60 k; at = dnth d; bl = (\<lambda>i. gbool (at i)); ns = (\<lambda>i m. map (\<lambda>j. at (i + j)) [0..<m]);
     gobj = (\<lambda>i. if at i = 0 then None else Some \<lparr>owner = at (i+1), live = bl (i+2), over = at (i+3)\<rparr>);
     gact = (\<lambda>i. if at i = 0 then None else Some \<lparr>signer = at (i+1), aop = gop (at (i+2)), aver = at (i+3), arun = at (i+4)\<rparr>);
     ginst = (\<lambda>i. if at i = 0 then None else Some \<lparr>iver = at (i+1), retired = bl (i+2), node = at (i+3), crashed = bl (i+4)\<rparr>);
     gchk = (\<lambda>i. if at i = 0 then None else Some \<lparr>cinst = at (i+1), cok = bl (i+2), ctruth = bl (i+3)\<rparr>) in
     \<lparr>obj = gobj 0, signed = map (\<lambda>j. gact (4 + 5 * j)) [0..<3], used = at 19,
      inst = map (\<lambda>j. ginst (20 + 5 * j)) [0..<2], running = ns 30 2, started = ns 32 2, delivered = ns 34 2,
      check = map (\<lambda>j. gchk (36 + 4 * j)) [0..<2], cache = ns 44 2, accepted = ns 46 3, deliveries = ns 49 3,
      starts = ns 52 2, was_deleted = bl 54, bad_key = bl 55, bad_o5 = bl 56, bad_uncommitted = bl 57,
      bad_run = bl 58, late_start = bl 59\<rparr>)"

section \<open>Checks\<close>

definition inv :: "rules \<Rightarrow> (state \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r good = inv_check init (cmds r) (step r) dec enc good"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r good n i ks \<Longrightarrow> s \<in> reach init (cmds r) (step r) \<Longrightarrow> good s"
  unfolding inv_def by (rule inv_check_sound)

end
