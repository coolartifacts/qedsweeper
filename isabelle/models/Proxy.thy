(* The proxy on pod I/O (src/models/proxy.rs): messages are pseudonymized before the node VM N
   sees them and restored after it. Three owners X, Y, Z with one pod each, N, and the trusted
   proxy P. At each tick P takes the messages from all outboxes and hands them to N as one
   batch; N delivers or drops each. Assumed, not modelled: encryption hides the content, all
   messages have the same size, N cannot guess a pseudonym. Message contents of any size: for the
   fixed rate, the checker runs with the contents 1 and 2 (and 0 for a dummy, AnyValue.thy), and
   sep_any_sound holds for all nonzero contents. *)

theory Proxy
  imports AnyValue
begin

definition NOWN :: nat where "NOWN = 3"
definition orders :: "nat list list" where
  "orders = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]"

record state =
  outbox :: "nat option list"
  inbox :: "nat option list"
  batch :: "(nat \<times> nat) option list"

record rules =
  fresh :: bool        \<comment> \<open>a fresh pseudonym for each message\<close>
  shuffle :: bool      \<comment> \<open>a random order within the batch\<close>
  fixed_rate :: bool   \<comment> \<open>each pod has one message in every batch, a dummy (0) if it sent none\<close>
  nvalues :: nat        \<comment> \<open>message contents 1 .. nvalues\<close>

definition fixed_pseudonyms :: rules where
  "fixed_pseudonyms = \<lparr>fresh = False, shuffle = True, fixed_rate = False, nvalues = 1\<rparr>"
definition fresh_pseudonyms :: rules where "fresh_pseudonyms = fixed_pseudonyms\<lparr>fresh := True\<rparr>"
definition fixed_rate_r :: rules where "fixed_rate_r = fresh_pseudonyms\<lparr>fixed_rate := True, nvalues := 2\<rparr>"

datatype cmd = Send nat nat | Read nat | Tick "nat list" | Deliver nat | Drop nat
datatype party = X | Y | Z | N | P
datatype view_t = VPod "nat option" "nat option" | VNode "nat option option list" | VProxy

definition tick1 :: "rules \<Rightarrow> state \<times> nat \<Rightarrow> nat \<Rightarrow> state \<times> nat" where
  "tick1 r = (\<lambda>(t, n) o'. case outbox t ! o' of
        Some v \<Rightarrow> (t\<lparr>outbox := (outbox t)[o' := None], batch := (batch t)[n := Some (o', v)]\<rparr>, n + 1)
      | None \<Rightarrow> if fixed_rate r then (t\<lparr>batch := (batch t)[n := Some (o', 0)]\<rparr>, n + 1) else (t, n))"

definition tick :: "rules \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> state" where
  "tick r s order = fst (foldl (tick1 r) (s\<lparr>batch := replicate NOWN None\<rparr>, 0) order)"

fun step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s (Send o' v) = (if outbox s ! o' \<noteq> None then None else Some (s\<lparr>outbox := (outbox s)[o' := Some v]\<rparr>))"
| "step r s (Read o') = (if inbox s ! o' = None then None else Some (s\<lparr>inbox := (inbox s)[o' := None]\<rparr>))"
| "step r s (Tick order) = Some (tick r s order)"
| "step r s (Deliver i) = (case batch s ! i of None \<Rightarrow> None | Some (o', v) \<Rightarrow>
     let s1 = s\<lparr>batch := (batch s)[i := None]\<rparr> in
     Some (if v \<noteq> 0 then s1\<lparr>inbox := (inbox s1)[o' := Some v]\<rparr> else s1))"
| "step r s (Drop i) = (if batch s ! i = None then None else Some (s\<lparr>batch := (batch s)[i := None]\<rparr>))"

definition cmds :: "rules \<Rightarrow> cmd list" where
  "cmds r = concat (map (\<lambda>o'. map (Send o') [1..<nvalues r + 1] @ [Read o', Deliver o', Drop o']) [0..<NOWN])
     @ map Tick (if shuffle r then orders else take 1 orders)"

definition init :: state where
  "init = \<lparr>outbox = replicate NOWN None, inbox = replicate NOWN None, batch = replicate NOWN None\<rparr>"

definition owner_party :: "nat \<Rightarrow> party" where
  "owner_party o' = (if o' = 0 then X else if o' = 1 then Y else Z)"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (Send o' _) = owner_party o'" | "actor (Read o') = owner_party o'"
| "actor (Tick _) = P" | "actor (Deliver _) = N" | "actor (Drop _) = N"

text \<open>N sees a position in the batch, and the sender only with fixed pseudonyms.\<close>
fun view :: "rules \<Rightarrow> party \<Rightarrow> state \<Rightarrow> view_t" where
  "view r X s = VPod (outbox s ! 0) (inbox s ! 0)"
| "view r Y s = VPod (outbox s ! 1) (inbox s ! 1)"
| "view r Z s = VPod (outbox s ! 2) (inbox s ! 2)"
| "view r N s = VNode (map (map_option (\<lambda>(o', _). if fresh r then None else Some o')) (batch s))"
| "view r P s = VProxy"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where
  "flows a b \<longleftrightarrow> a = b \<or> a = P \<or> (a = N \<and> b \<noteq> P)"

fun vary_x :: "cmd \<Rightarrow> cmd" where
  "vary_x (Send o' v) = (if o' = 0 then Send o' (3 - v) else Send o' v)"
| "vary_x c = c"

section \<open>Who sent: two runs in which X sends in one and Z in the other\<close>

datatype pcmd = Same cmd | Sends nat nat | PTick "nat list"

definition scmds :: "rules \<Rightarrow> pcmd list" where
  "scmds r = List.map_filter (\<lambda>c. case c of Tick o' \<Rightarrow> Some (PTick o')
       | Send o' _ \<Rightarrow> if o' = 1 then Some (Same c) else None
       | Read o' \<Rightarrow> if o' = 1 then Some (Same c) else None
       | _ \<Rightarrow> Some (Same c)) (cmds r)
     @ [Sends 0 0, Sends 0 2, Sends 2 0, Sends 2 2]"

text \<open>The totals stay equal: both sends must succeed. If the senders differ, X is in one run and
  Z in the other, and the second run uses the order with their places exchanged.\<close>
fun sstep2 :: "rules \<Rightarrow> state \<times> state \<Rightarrow> pcmd \<Rightarrow> (state \<times> state) option" where
  "sstep2 r (s, t) (Same c) = (case (step r s c, step r t c) of (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (dflt s a, dflt t b))"
| "sstep2 r (s, t) (Sends a b) = (case (step r s (Send a 1), step r t (Send b 1)) of (Some s', Some t') \<Rightarrow> Some (s', t') | _ \<Rightarrow> None)"
| "sstep2 r (s, t) (PTick order) = (let differ = ((outbox s ! 0 \<noteq> None) \<noteq> (outbox t ! 0 \<noteq> None));
     second = (if shuffle r \<and> differ then map (\<lambda>o'. 2 - o') order else order) in
     (case (step r s (Tick order), step r t (Tick second)) of (Some s', Some t') \<Rightarrow> Some (s', t') | _ \<Rightarrow> None))"

definition senders_ok :: "rules \<Rightarrow> state \<times> state \<Rightarrow> bool" where
  "senders_ok r x \<longleftrightarrow> view r N (fst x) = view r N (snd x) \<and> view r Y (fst x) = view r Y (snd x)"

section \<open>Keys (not trusted)\<close>

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack (map (dopt id) (outbox s) @ map (dopt id) (inbox s)
     @ concat (map (\<lambda>m. case m of None \<Rightarrow> [0, 0, 0] | Some (o', v) \<Rightarrow> [1, o', v]) (batch s)))"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 15 k; at = dnth d in
     \<lparr>outbox = map (\<lambda>j. gopt id (at j)) [0..<3], inbox = map (\<lambda>j. gopt id (at (3 + j))) [0..<3],
      batch = map (\<lambda>j. let i = 6 + 3 * j in if at i = 0 then None else Some (at (i + 1), at (i + 2))) [0..<3]\<rparr>)"

section \<open>Checks\<close>

text \<open>What the step needs of a state, whatever its contents; the checker tests it in every state.\<close>
definition wf :: "state \<Rightarrow> bool" where
  "wf s \<longleftrightarrow> length (outbox s) = NOWN \<and> length (inbox s) = NOWN \<and> length (batch s) = NOWN"

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sepw_check init (cmds r) (step r) flows actor (view r) wf dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sepw_check_sound)

definition sec :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sec r = sec_check init (cmds r) (step r) vary_x (view r) [Y, Z, N] dec enc"

theorem sec_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec r n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow> u \<in> {Y, Z, N} \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (map vary_x cs))"
  unfolding sec_def by (drule sec_check_sound) auto

definition senders :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "senders r = inv_check (init, init) (scmds r) (sstep2 r) (map_prod dec dec) (map_prod enc enc) (senders_ok r)"

theorem senders_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. senders r n i ks \<Longrightarrow> x \<in> reach (init, init) (scmds r) (sstep2 r) \<Longrightarrow> senders_ok r x"
  unfolding senders_def by (rule inv_check_sound)


section \<open>Values of any size\<close>

definition K :: "nat set" where "K = {0}"

interpretation lab: labels K 1 2 by standard (auto simp: K_def)

definition ren :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "ren a = cls K 1 2 a"

lemma ren_0 [simp]: "ren a 0 = 0" and ren_eq0 [simp]: "ren a x = 0 \<longleftrightarrow> x = 0"
  and ren_gt0 [simp]: "0 < ren a x \<longleftrightarrow> 0 < x"
  and ren_nz: "x \<noteq> 0 \<Longrightarrow> ren a x \<in> {1, 2}"
  by (auto simp: ren_def cls_def K_def)

lemma ren_sep: "(\<forall>a. ren a x = ren a y) \<Longrightarrow> x = y"
  unfolding ren_def by (rule lab.h_sep)

lemma ren_sep_opt: "(\<forall>a. map_option (ren a) p = map_option (ren a) q) \<Longrightarrow> p = q"
  by (erule sep_opt) (erule ren_sep)

definition rs :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "rs a s = \<lparr>outbox = map (map_option (ren a)) (outbox s), inbox = map (map_option (ren a)) (inbox s),
     batch = map (map_option (apsnd (ren a))) (batch s)\<rparr>"

fun rc :: "nat \<Rightarrow> cmd \<Rightarrow> cmd" where
  "rc a (Send o' v) = Send o' (ren a v)"
| "rc a c = c"

text \<open>The commands of the real model: those of the checker, with any nonzero content sent.\<close>
definition real :: "rules \<Rightarrow> cmd \<Rightarrow> bool" where
  "real r c \<longleftrightarrow> c \<in> set (cmds r) \<or> (\<exists>o' v. c = Send o' v \<and> o' < NOWN \<and> v \<noteq> 0)"

lemma rs_simps [simp]: "outbox (rs a s) = map (map_option (ren a)) (outbox s)"
  "inbox (rs a s) = map (map_option (ren a)) (inbox s)" "batch (rs a s) = map (map_option (apsnd (ren a))) (batch s)"
  by (simp_all add: rs_def)

lemma wf_rs [simp]: "wf (rs a s) = wf s"
  by (simp add: wf_def)

lemma tick1_rs:
  assumes "o' < length (outbox t)"
  shows "tick1 r (rs a t, n) o' = apfst (rs a) (tick1 r (t, n) o')"
  using assms by (cases "outbox t ! o'") (auto simp: tick1_def rs_def map_update)

lemma tick1_len: "length (outbox (fst (tick1 r (t, n) o'))) = length (outbox t)"
  by (cases "outbox t ! o'") (auto simp: tick1_def)

lemma fold_rs: "set os \<subseteq> {..<length (outbox t)} \<Longrightarrow>
    foldl (tick1 r) (rs a t, n) os = apfst (rs a) (foldl (tick1 r) (t, n) os)"
proof (induction os arbitrary: t n)
  case Nil then show ?case by simp
next
  case (Cons o' os)
  obtain t' n' where p: "tick1 r (t, n) o' = (t', n')" by (cases "tick1 r (t, n) o'")
  have l: "length (outbox t') = length (outbox t)" using tick1_len[of r t n o'] p by simp
  have "tick1 r (rs a t, n) o' = (rs a t', n')" using tick1_rs[of o' t r a n] Cons.prems p by simp
  then show ?case using Cons.IH[of t' n'] Cons.prems p l by simp
qed

lemma tick_rs: "wf s \<Longrightarrow> set order \<subseteq> {..<NOWN} \<Longrightarrow> tick r (rs a s) order = rs a (tick r s order)"
proof -
  assume w: "wf s" and o: "set order \<subseteq> {..<NOWN}"
  have e: "(rs a s)\<lparr>batch := replicate NOWN None\<rparr> = rs a (s\<lparr>batch := replicate NOWN None\<rparr>)"
    by (simp add: rs_def)
  have l: "set order \<subseteq> {..<length (outbox (s\<lparr>batch := replicate NOWN None\<rparr>))}" using w o by (simp add: wf_def)
  show ?thesis unfolding tick_def e fold_rs[OF l] by (simp add: apfst_def map_prod_def split_beta)
qed

lemma orders_lt: "order \<in> set orders \<Longrightarrow> set order \<subseteq> {..<NOWN}"
  by (auto simp: orders_def NOWN_def)

lemma edge:
  assumes w: "wf s" and c: "real r c"
  shows "step r (rs a s) (rc a c) = map_option (rs a) (step r s c)"
proof (cases c)
  case (Send o' v)
  have "o' < NOWN" using c Send by (auto simp: real_def cmds_def NOWN_def)
  then have "o' < length (outbox s)" using w by (simp add: wf_def)
  then show ?thesis using Send by (auto simp: rs_def map_update)
next
  case (Read o')
  have "o' < NOWN" using c Read by (auto simp: real_def cmds_def NOWN_def)
  then have "o' < length (inbox s)" using w by (simp add: wf_def)
  then show ?thesis using Read by (auto simp: rs_def map_update)
next
  case (Tick order)
  have "order \<in> set orders" using c Tick by (auto simp: real_def cmds_def dest: in_set_takeD split: if_splits)
  then show ?thesis using Tick tick_rs[OF w orders_lt] by simp
next
  case (Deliver i)
  have "i < NOWN" using c Deliver by (auto simp: real_def cmds_def NOWN_def)
  then have "i < length (batch s)" using w by (simp add: wf_def)
  then show ?thesis using Deliver by (cases "batch s ! i") (auto simp: rs_def map_update Let_def)
next
  case (Drop i)
  have "i < NOWN" using c Drop by (auto simp: real_def cmds_def NOWN_def)
  then have "i < length (batch s)" using w by (simp add: wf_def)
  then show ?thesis using Drop by (auto simp: rs_def map_update)
qed

lemma send_in:
  assumes "o' < NOWN" "1 \<le> w" "w \<le> nvalues r"
  shows "Send o' w \<in> set (cmds r)"
proof -
  let ?f = "\<lambda>o'. map (Send o') [1..<nvalues r + 1] @ [Read o', Deliver o', Drop o']"
  have "w \<in> set [1..<nvalues r + 1]" using assms by (simp only: set_upt) auto
  then have "Send o' w \<in> set (?f o')" by (simp only: set_append set_map) (rule UnI1, rule imageI)
  moreover have "o' \<in> set [0..<NOWN]" using assms by simp
  ultimately have "Send o' w \<in> set (concat (map ?f [0..<NOWN]))" by auto
  then show ?thesis by (simp add: cmds_def)
qed

lemma rc_cover: "nvalues r = 2 \<Longrightarrow> real r c \<Longrightarrow> rc a c \<in> set (cmds r)"
proof -
  assume nv: "nvalues r = 2" and c: "real r c"
  show ?thesis
  proof (cases c)
    case (Send o' v)
    then have "o' < NOWN" "v \<noteq> 0" using c nv by (auto simp: real_def cmds_def NOWN_def)
    then show ?thesis using Send nv ren_nz[of v a] send_in[of o' "ren a v" r] by auto
  qed (use c in \<open>auto simp: real_def\<close>)
qed

lemma actor_rc [simp]: "actor (rc a c) = actor c"
  by (cases c) simp_all

fun rview :: "(nat \<Rightarrow> nat) \<Rightarrow> view_t \<Rightarrow> view_t" where
  "rview f (VPod x y) = VPod (map_option f x) (map_option f y)"
| "rview f v = v"

lemma view_rs: "wf s \<Longrightarrow> view r u (rs a s) = rview (ren a) (view r u s)"
  by (cases u) (auto simp: wf_def NOWN_def comp_def split_def apsnd_def map_prod_def option.map_comp cong: if_cong)

lemma rview_sep: "(\<forall>a. rview (ren a) v = rview (ren a) w) \<Longrightarrow> v = w"
proof (cases v; cases w)
  fix x y x' y' assume all: "\<forall>a. rview (ren a) v = rview (ren a) w" and v: "v = VPod x y" and w: "w = VPod x' y'"
  have "x = x'" by (rule ren_sep_opt) (use all v w in simp)
  moreover have "y = y'" by (rule ren_sep_opt) (use all v w in simp)
  ultimately show "v = w" using v w by simp
qed auto

text \<open>For any nonzero contents the pods send, in any order.\<close>
theorem sep_any_sound:
  "nvalues r = 2 \<Longrightarrow> 0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> \<forall>c \<in> set cs. real r c \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def
proof (rule sep_any[where rs = rs and rc = rc and real = "real r"])
  assume nv: "nvalues r = 2"
  show "\<And>a. rs a init = init" by (simp add: init_def rs_def)
  show "\<And>a c. real r c \<Longrightarrow> rc a c \<in> set (cmds r)" by (rule rc_cover[OF nv])
  show "\<And>a s c. wf s \<Longrightarrow> real r c \<Longrightarrow> step r (rs a s) (rc a c) = map_option (rs a) (step r s c)" by (rule edge)
  show "\<And>s t. wf s \<Longrightarrow> wf t \<Longrightarrow> (\<forall>a. view r u (rs a s) = view r u (rs a t)) \<Longrightarrow> view r u s = view r u t"
    using view_rs rview_sep by metis
qed auto

end
