(* The proxy on pod I/O (src/models/proxy.rs): messages are pseudonymized before the node VM N
   sees them and restored after it. Three owners X, Y, Z with one pod each, N, and the trusted
   proxy P. At each tick P takes the messages from all outboxes and hands them to N as one
   batch; N delivers or drops each. Assumed, not modelled: encryption hides the content, all
   messages have the same size, N cannot guess a pseudonym. *)

theory Proxy
  imports Sweep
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
definition fixed_rate_r :: rules where "fixed_rate_r = fresh_pseudonyms\<lparr>fixed_rate := True\<rparr>"

datatype cmd = Send nat nat | Read nat | Tick "nat list" | Deliver nat | Drop nat
datatype party = X | Y | Z | N | P
datatype view_t = VPod "nat option" "nat option" | VNode "nat option option list" | VProxy

definition tick :: "rules \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> state" where
  "tick r s order = fst (foldl (\<lambda>(t, n) o'. case outbox t ! o' of
        Some v \<Rightarrow> (t\<lparr>outbox := (outbox t)[o' := None], batch := (batch t)[n := Some (o', v)]\<rparr>, n + 1)
      | None \<Rightarrow> if fixed_rate r then (t\<lparr>batch := (batch t)[n := Some (o', 0)]\<rparr>, n + 1) else (t, n))
     (s\<lparr>batch := replicate NOWN None\<rparr>, 0) order)"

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

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sep_check init (cmds r) (step r) flows actor (view r) dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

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

end
