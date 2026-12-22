(* Connecting a pod to another owner's network or volume in qed8s (src/models/joining.rs):
   O1, O9. Owner A's pod declares resource R of owner B; the pod may use R only while a live
   approval signed by B names it. The network may submit any signed action again at any time;
   the node VM may break a connection. *)

theory Joining
  imports Sweep
begin

definition NA :: nat where "NA = 3"    \<comment> \<open>action IDs\<close>
definition NAP :: nat where "NAP = 2"  \<comment> \<open>approval object IDs\<close>
definition A :: nat where "A = 0"
definition B :: nat where "B = 1"

datatype op = CreateApproval | DeleteApproval nat | DeletePod | DeleteRes

record action_r = signer :: nat  aop :: op  aobj :: nat
record approval_r = asigner :: nat  alive :: bool
record check_r = cok :: bool  ctruth :: bool

record state =
  pod_live :: bool
  res_live :: bool
  approvals :: "approval_r option list"
  signed :: "action_r option list"
  used :: nat
  check :: "check_r option"
  connected :: bool
  cache :: bool
  accepted :: "nat list"
  withdrawn :: nat
  bad_old :: bool
  late_connect :: bool

record rules =
  used_check :: bool           \<comment> \<open>O1: an action ID is accepted only once\<close>
  no_id_reuse :: bool          \<comment> \<open>object IDs are never reused\<close>
  owner_check :: bool          \<comment> \<open>O9: an approval must be signed by the resource's owner\<close>
  fresh_read :: bool           \<comment> \<open>the node agent reads the committed state\<close>
  conditional_connect :: bool  \<comment> \<open>O9: a connect is a conditional log entry\<close>

definition spec :: rules where
  "spec = \<lparr>used_check = True, no_id_reuse = True, owner_check = True, fresh_read = True, conditional_connect = True\<rparr>"
definition old_spec :: rules where "old_spec = spec\<lparr>conditional_connect := False\<rparr>"

datatype cmd = Sign nat op | Submit nat | Begin | Finish | Disconnect | Refresh

definition common_ok :: "state \<Rightarrow> bool" where
  "common_ok s \<longleftrightarrow> list_all (\<lambda>n. n \<le> 1) (accepted s) \<and>
     (\<forall>i \<in> set [0..<NAP]. \<not> (has (withdrawn s) i \<and> (case approvals s ! i of Some a \<Rightarrow> alive a | None \<Rightarrow> False)))"

definition old_ok :: "state \<Rightarrow> bool" where "old_ok s \<longleftrightarrow> common_ok s \<and> \<not> bad_old s"
definition spec_ok :: "state \<Rightarrow> bool" where "spec_ok s \<longleftrightarrow> common_ok s \<and> \<not> late_connect s"

text \<open>Joined, by the truth (an approval signed by B) and as the platform computes it.\<close>
definition joined_truth :: "state \<Rightarrow> bool" where
  "joined_truth s \<longleftrightarrow> pod_live s \<and> res_live s \<and> (\<exists>x \<in> set (approvals s). case x of Some a \<Rightarrow> alive a \<and> asigner a = B | None \<Rightarrow> False)"
definition joined_computed :: "state \<Rightarrow> bool" where
  "joined_computed s \<longleftrightarrow> pod_live s \<and> res_live s \<and> (\<exists>x \<in> set (approvals s). case x of Some a \<Rightarrow> alive a | None \<Rightarrow> False)"

definition apply_op :: "rules \<Rightarrow> state \<Rightarrow> action_r \<Rightarrow> state option" where
  "apply_op r s a = (case aop a of
     CreateApproval \<Rightarrow> (let i = aobj a;
         free = (case approvals s ! i of None \<Rightarrow> True | Some x \<Rightarrow> \<not> no_id_reuse r \<and> \<not> alive x) in
       if \<not> free \<or> \<not> res_live s \<or> (owner_check r \<and> signer a \<noteq> B) then None
       else Some (s\<lparr>approvals := (approvals s)[i := Some \<lparr>asigner = signer a, alive = True\<rparr>]\<rparr>))
   | DeleteApproval i \<Rightarrow> (case approvals s ! i of None \<Rightarrow> None | Some x \<Rightarrow>
       if \<not> alive x \<or> signer a \<noteq> asigner x then None
       else Some (s\<lparr>approvals := (approvals s)[i := Some (x\<lparr>alive := False\<rparr>)], withdrawn := add (withdrawn s) i\<rparr>))
   | DeletePod \<Rightarrow> (if signer a \<noteq> A \<or> \<not> pod_live s then None else Some (s\<lparr>pod_live := False\<rparr>))
   | DeleteRes \<Rightarrow> (if signer a \<noteq> B \<or> \<not> res_live s then None else Some (s\<lparr>res_live := False\<rparr>)))"

definition submit :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> state option" where
  "submit r s k = (case signed s ! k of None \<Rightarrow> None | Some a \<Rightarrow>
     if used_check r \<and> has (used s) k then None
     else map_option (\<lambda>s'. s'\<lparr>used := add (used s) k, accepted := (accepted s)[k := min 2 (accepted s ! k + 1)]\<rparr>)
            (apply_op r s a))"

text \<open>The approval ID a new approval gets: one not used or announced, else (with reuse) a withdrawn one.\<close>
definition new_approval :: "rules \<Rightarrow> state \<Rightarrow> nat option" where
  "new_approval r s = (let taken = (\<lambda>i. approvals s ! i \<noteq> None \<or>
         (\<exists>x \<in> set (signed s). case x of Some a \<Rightarrow> aop a = CreateApproval \<and> aobj a = i | None \<Rightarrow> False)) in
     case find (\<lambda>i. \<not> taken i) [0..<NAP] of Some i \<Rightarrow> Some i | None \<Rightarrow>
       if no_id_reuse r then None
       else find (\<lambda>i. case approvals s ! i of Some x \<Rightarrow> \<not> alive x | None \<Rightarrow> False) [0..<NAP])"

fun step0 :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step0 r s (Sign g x) = (case first_none (signed s) of None \<Rightarrow> None | Some k \<Rightarrow>
     (case (if x = CreateApproval then new_approval r s else Some 0) of None \<Rightarrow> None | Some ob \<Rightarrow>
       Some (s\<lparr>signed := (signed s)[k := Some \<lparr>signer = g, aop = x, aobj = ob\<rparr>]\<rparr>)))"
| "step0 r s (Submit k) = submit r s k"
| "step0 r s Begin = (if check s \<noteq> None \<or> connected s then None else
     Some (s\<lparr>check := Some \<lparr>cok = (if fresh_read r then joined_computed s else cache s), ctruth = joined_truth s\<rparr>\<rparr>))"
| "step0 r s Finish = (case check s of None \<Rightarrow> None | Some ch \<Rightarrow>
     let s1 = s\<lparr>check := None\<rparr> in
     if cok ch \<and> (\<not> conditional_connect r \<or> joined_computed s1) then
       Some (s1\<lparr>connected := True, bad_old := (bad_old s1 \<or> \<not> ctruth ch),
                late_connect := (late_connect s1 \<or> \<not> joined_truth s1)\<rparr>)
     else Some s1)"
| "step0 r s Disconnect = (if \<not> connected s then None else Some (s\<lparr>connected := False\<rparr>))"
| "step0 r s Refresh = Some (s\<lparr>cache := joined_computed s\<rparr>)"

definition step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s c = (case step0 r s c of Some t \<Rightarrow> if t = s then None else Some t | None \<Rightarrow> None)"

definition cmds :: "rules \<Rightarrow> cmd list" where
  "cmds r = [Sign B CreateApproval, Sign A CreateApproval, Sign A DeletePod, Sign B DeleteRes, Begin, Finish, Disconnect]
     @ map (\<lambda>i. Sign B (DeleteApproval i)) [0..<NAP] @ map Submit [0..<NA] @ (if fresh_read r then [] else [Refresh])"

definition init :: state where
  "init = \<lparr>pod_live = True, res_live = True, approvals = replicate NAP None, signed = replicate NA None,
     used = 0, check = None, connected = False, cache = False, accepted = replicate NA 0, withdrawn = 0,
     bad_old = False, late_connect = False\<rparr>"

section \<open>Keys (not trusted)\<close>

fun dop :: "op \<Rightarrow> nat" where
  "dop CreateApproval = 0" | "dop DeletePod = 1" | "dop DeleteRes = 2" | "dop (DeleteApproval i) = 3 + i"
definition gop :: "nat \<Rightarrow> op" where
  "gop d = (if d = 0 then CreateApproval else if d = 1 then DeletePod else if d = 2 then DeleteRes else DeleteApproval (d - 3))"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack ([dbool (pod_live s), dbool (res_live s)]
     @ concat (map (\<lambda>x. case x of None \<Rightarrow> [0, 0, 0] | Some a \<Rightarrow> [1, asigner a, dbool (alive a)]) (approvals s))
     @ concat (map (\<lambda>x. case x of None \<Rightarrow> [0, 0, 0, 0] | Some a \<Rightarrow> [1, signer a, dop (aop a), aobj a]) (signed s))
     @ [used s] @ (case check s of None \<Rightarrow> [0, 0, 0] | Some c \<Rightarrow> [1, dbool (cok c), dbool (ctruth c)])
     @ [dbool (connected s), dbool (cache s)] @ accepted s @ [withdrawn s, dbool (bad_old s), dbool (late_connect s)])"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 32 k; at = dnth d; bl = (\<lambda>i. gbool (at i));
     gap = (\<lambda>i. if at i = 0 then None else Some \<lparr>asigner = at (i+1), alive = bl (i+2)\<rparr>);
     gact = (\<lambda>i. if at i = 0 then None else Some \<lparr>signer = at (i+1), aop = gop (at (i+2)), aobj = at (i+3)\<rparr>) in
     \<lparr>pod_live = bl 0, res_live = bl 1, approvals = [gap 2, gap 5], signed = [gact 8, gact 12, gact 16],
      used = at 20, check = (if at 21 = 0 then None else Some \<lparr>cok = bl 22, ctruth = bl 23\<rparr>),
      connected = bl 24, cache = bl 25, accepted = [at 26, at 27, at 28], withdrawn = at 29,
      bad_old = bl 30, late_connect = bl 31\<rparr>)"

section \<open>Checks\<close>

definition inv :: "rules \<Rightarrow> (state \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r good = inv_check init (cmds r) (step r) dec enc good"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r good n i ks \<Longrightarrow> s \<in> reach init (cmds r) (step r) \<Longrightarrow> good s"
  unfolding inv_def by (rule inv_check_sound)

end
