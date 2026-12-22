(* The checker for any finite model, and what an accepted list means.

   A model is a start state, a list of commands and a partial step function, written in
   Isabelle. The search (Rust, CUDA) is not trusted: it only proposes a list of states, each
   given as a key (an integer, or a pair of integers for two runs). The checker reads each key
   with dec, recomputes every step with the model's step function, and looks the result up
   with enc. It also tests dec (enc y) = y, so that neither dec nor enc needs a proof: the
   theorems below hold for every dec and enc.

   1. check_sound: if every part of the check accepts, the property holds in every reachable
      state. The parts split the list for parallel runs; each part reads the whole list.
   2. sep_sound: separation for one observer u, from the list of pairs of two runs, the
      second without the commands of domains that may not influence u (purge).
   3. secret_sound: an observer sees the same whether or not vary changes the commands. *)

theory Sweep
  imports Main "HOL-Library.IArray" "HOL-Library.Product_Lexorder" "HOL-Library.Code_Target_Numeral"
begin

section \<open>Models, runs and the checker\<close>

inductive_set reach :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> 's set"
  for init cmds step where
  start: "init \<in> reach init cmds step"
| succ: "s \<in> reach init cmds step \<Longrightarrow> c \<in> set cmds \<Longrightarrow> step s c = Some t \<Longrightarrow> t \<in> reach init cmds step"

text \<open>A refused command leaves the state as it is.\<close>
definition dflt :: "'a \<Rightarrow> 'a option \<Rightarrow> 'a" where
  "dflt x y = (case y of None \<Rightarrow> x | Some z \<Rightarrow> z)"

definition run :: "'s \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> 'c list \<Rightarrow> 's" where
  "run init step cs = foldl (\<lambda>s c. dflt s (step s c)) init cs"

lemma run_snoc [simp]: "run init step (cs @ [c]) = dflt (run init step cs) (step (run init step cs) c)"
  by (simp add: run_def)

lemma run_Nil [simp]: "run init step [] = init"
  by (simp add: run_def)

lemma run_reach: "set cs \<subseteq> set cmds \<Longrightarrow> run init step cs \<in> reach init cmds step"
proof (induction cs rule: rev_induct)
  case Nil then show ?case by (simp add: reach.start)
next
  case (snoc c cs)
  then have r: "run init step cs \<in> reach init cmds step" and c: "c \<in> set cmds" by auto
  show ?case
    using reach.succ[OF r c] r by (cases "step (run init step cs) c") (auto simp: dflt_def)
qed

lemma mid_dec: "lo < hi \<Longrightarrow> hi - Suc ((lo + hi) div 2) < hi - (lo::nat)"
  "lo < hi \<Longrightarrow> (lo + hi) div 2 - lo < hi - (lo::nat)"
  by presburger+

text \<open>The list is kept as arrays of at most 2^20 keys each, so that no array exceeds the limits
  of Poly/ML. A key is fetched by its place in the whole list; any place may be asked for.\<close>
function chunks :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "chunks c xs = (if c = 0 \<or> drop c xs = [] then [xs] else take c xs # chunks c (drop c xs))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, xs). length xs)") auto

declare chunks.simps [simp del]

lemma concat_chunks: "concat (chunks c xs) = xs"
proof (induction c xs rule: chunks.induct)
  case (1 c xs)
  show ?case
  proof (cases "c = 0 \<or> drop c xs = []")
    case True then show ?thesis by (subst chunks.simps) simp
  next
    case False then show ?thesis using "1.IH" by (subst chunks.simps) simp
  qed
qed

definition csize :: nat where "csize = 1048576"

definition bget :: "'k iarray iarray \<Rightarrow> nat \<Rightarrow> 'k option" where
  "bget b m = (let q = m div csize; r = m mod csize in
     if q < IArray.length b then (let c = IArray.sub b q in
       if r < IArray.length c then Some (IArray.sub c r) else None) else None)"

lemma bget_sound: "bget b m = Some k \<Longrightarrow> k \<in> set (concat (map IArray.list_of (IArray.list_of b)))"
proof -
  assume g: "bget b m = Some k"
  obtain xs where b: "b = IArray xs" by (cases b)
  let ?q = "m div csize" and ?r = "m mod csize"
  obtain ys where c: "IArray.sub b ?q = IArray ys" by (cases "IArray.sub b ?q")
  have q: "?q < length xs" and r: "?r < length ys" and k: "ys ! ?r = k"
    using g c by (auto simp: bget_def b Let_def split: if_splits)
  have "IArray ys \<in> set xs" using q c b by (metis IArray.sub_def list_of.simps nth_mem)
  then show ?thesis using r k b by (auto intro!: bexI[of _ "IArray ys"])
qed

text \<open>Binary search over places lo to hi.\<close>
function bs :: "(nat \<Rightarrow> 'k::linorder option) \<Rightarrow> 'k \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bs g k lo hi = (if lo < hi then (let m = (lo + hi) div 2 in case g m of None \<Rightarrow> False | Some x \<Rightarrow>
     if x < k then bs g k (Suc m) hi else if k < x then bs g k lo m else True) else False)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(g, k, lo, hi). hi - lo)") (auto simp: mid_dec)

declare bs.simps [simp del]

lemma bs_sound: "bs g k lo hi \<Longrightarrow> \<exists>m. g m = Some k"
proof (induction g k lo hi rule: bs.induct)
  case (1 g k lo hi)
  let ?m = "(lo + hi) div 2"
  have lt: "lo < hi" using "1.prems" by (subst (asm) bs.simps) (auto split: if_splits)
  show ?case
  proof (cases "g ?m")
    case None then show ?thesis using "1.prems" lt by (subst (asm) bs.simps) (simp add: Let_def)
  next
    case (Some x)
    show ?thesis
    proof (cases "x < k")
      case True
      then show ?thesis using "1.IH"(1)[OF lt refl Some True] "1.prems" lt Some by (subst (asm) bs.simps) (simp add: Let_def)
    next
      case F1: False
      show ?thesis
      proof (cases "k < x")
        case True
        then show ?thesis using "1.IH"(2)[OF lt refl Some F1 True] "1.prems" lt Some F1 by (subst (asm) bs.simps) (simp add: Let_def)
      next
        case False
        then have "x = k" using F1 by simp
        then show ?thesis using Some by blast
      qed
    qed
  qed
qed

text \<open>Part i of n: the places i, i + n, i + 2n, ... of the array.\<close>
function alls :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "alls f n len j = (if j < len then f j \<and> alls f n len (j + max n 1) else True)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(f, n, len, j). len - j)") auto

declare alls.simps [simp del]

lemma alls_sound: "alls f n len j \<Longrightarrow> 0 < n \<Longrightarrow> j \<le> k \<Longrightarrow> k < len \<Longrightarrow> k mod n = j mod n \<Longrightarrow> f k"
proof (induction f n len j rule: alls.induct)
  case (1 f n len j)
  have jl: "j < len" using "1.prems" by linarith
  have mx: "max n (Suc 0) = n" "max n 1 = n" using "1.prems"(2) by (cases n; auto simp: max_def)+
  have unf: "alls f n len j = (f j \<and> alls f n len (j + n))"
    using jl by (subst alls.simps) (simp add: mx)
  have fj: "f j" and rest: "alls f n len (j + n)" using unf "1.prems"(1) by simp_all
  show ?case
  proof (cases "k = j")
    case True then show ?thesis using fj by simp
  next
    case False
    then have "j < k" using "1.prems" by simp
    then have "n dvd k - j" using "1.prems"(5) by (simp add: mod_eq_dvd_iff_nat)
    then have "n \<le> k - j" using \<open>j < k\<close> by (simp add: dvd_imp_le)
    then have "j + n \<le> k" using \<open>j < k\<close> by linarith
    moreover have "k mod n = (j + n) mod n" using "1.prems"(5) by simp
    moreover have "alls f n len (j + n) \<Longrightarrow> j + n \<le> k \<Longrightarrow> k mod n = (j + n) mod n \<Longrightarrow> f k"
      using "1.IH"[OF jl] "1.prems"(2,4) by (simp only: mx)
    ultimately show ?thesis using rest by blast
  qed
qed

text \<open>Part i of n of the check: every key is looked up in the whole list, and in each array the
  states at the places i, i + n, ... are checked.\<close>
definition check_part :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('k::linorder \<Rightarrow> 's) \<Rightarrow>
    ('s \<Rightarrow> 'k) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'k list \<Rightarrow> bool" where
  "check_part init cmds step dec enc good n i ks =
     (let b = IArray (map IArray (chunks csize ks)); len = length ks;
          ok = (\<lambda>y. let k = enc y in bs (bget b) k 0 len \<and> dec k = y) in
      ok init \<and>
      alls (\<lambda>q. let c = IArray.sub b q in alls (\<lambda>r. let x = dec (IArray.sub c r) in good x \<and>
        list_all (\<lambda>c. case step x c of None \<Rightarrow> True | Some y \<Rightarrow> ok y) cmds) n (IArray.length c) i)
        1 (IArray.length b) 0)"

theorem check_sound:
  assumes n: "0 < n"
    and chk: "\<forall>i < n. check_part init cmds step dec enc good n i ks"
    and s: "s \<in> reach init cmds step"
  shows "good s"
proof -
  let ?L = "dec ` set ks"
  let ?cs = "chunks csize ks"
  let ?b = "IArray (map IArray ?cs)"
  let ?ok = "\<lambda>y. let k = enc y in bs (bget ?b) k 0 (length ks) \<and> dec k = y"
  have found: "bs (bget ?b) k 0 (length ks) \<Longrightarrow> k \<in> set ks" for k
    using bs_sound[of "bget ?b" k 0 "length ks"] bget_sound[of ?b] by (auto simp: concat_chunks comp_def)
  have ok: "y \<in> ?L" if "?ok y" for y
    using found that by (metis image_eqI)
  have ini: "init \<in> ?L" using chk n ok unfolding check_part_def Let_def by auto
  have each: "good (dec k) \<and> (\<forall>c \<in> set cmds. case step (dec k) c of None \<Rightarrow> True
                 | Some y \<Rightarrow> y \<in> ?L)" if k: "k \<in> set ks" for k
  proof -
    have "k \<in> set (concat ?cs)" using k by (simp add: concat_chunks)
    then obtain q r where q: "q < length ?cs" and r: "r < length (?cs ! q)" and kq: "?cs ! q ! r = k"
      by (auto simp: in_set_conv_nth set_concat)
    let ?f = "\<lambda>r. let x = dec (IArray.sub (IArray (?cs ! q)) r) in good x \<and>
        list_all (\<lambda>c. case step x c of None \<Rightarrow> True | Some y \<Rightarrow> ?ok y) cmds"
    have "r mod n < n" using n by simp
    then have outer: "alls (\<lambda>q. let c = IArray.sub ?b q in alls (\<lambda>r. let x = dec (IArray.sub c r) in good x \<and>
        list_all (\<lambda>c. case step x c of None \<Rightarrow> True | Some y \<Rightarrow> ?ok y) cmds) n (IArray.length c) (r mod n))
        1 (IArray.length ?b) 0"
      using chk unfolding check_part_def Let_def by auto
    have "let c = IArray.sub ?b q in alls (\<lambda>r. let x = dec (IArray.sub c r) in good x \<and>
        list_all (\<lambda>c. case step x c of None \<Rightarrow> True | Some y \<Rightarrow> ?ok y) cmds) n (IArray.length c) (r mod n)"
      by (rule alls_sound[OF outer]) (use q in auto)
    then have "alls ?f n (length (?cs ! q)) (r mod n)" using q by (simp add: Let_def)
    then have "?f r" by (rule alls_sound) (use n r in auto)
    then show ?thesis using kq ok by (auto simp: Let_def list_all_iff split: option.splits)
  qed
  have "s \<in> ?L" using s
  proof (induction rule: reach.induct)
    case start then show ?case by (rule ini)
  next
    case (succ s c t)
    then obtain k where k: "k \<in> set ks" "s = dec k" by blast
    then show ?case using each[OF k(1)] succ.hyps(2,3) by fastforce
  qed
  then show ?thesis using each by blast
qed

section \<open>Separation: two runs side by side\<close>

text \<open>For the observer u, a command of a domain that may influence u runs in both runs (True),
  any other command only in the first (False). The second run is the purge of the first.\<close>
definition pcmds :: "('d \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow> ('c \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> 'c list \<Rightarrow> (bool \<times> 'c) list" where
  "pcmds flows actor u cmds = map (\<lambda>c. (flows (actor c) u, c)) cmds"

definition pstep :: "('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> 's \<times> 's \<Rightarrow> bool \<times> 'c \<Rightarrow> ('s \<times> 's) option" where
  "pstep step x bc = (let (s, t) = x; (both, c) = bc in
     if both then (case (step s c, step t c) of (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (dflt s a, dflt t b))
     else map_option (\<lambda>s'. (s', t)) (step s c))"

definition purge :: "('d \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow> ('c \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> 'c list \<Rightarrow> 'c list" where
  "purge flows actor u cs = filter (\<lambda>c. flows (actor c) u) cs"

lemma pair_reach:
  "set cs \<subseteq> set cmds \<Longrightarrow> (run init step cs, run init step (purge flows actor u cs))
     \<in> reach (init, init) (pcmds flows actor u cmds) (pstep step)"
proof (induction cs rule: rev_induct)
  case Nil then show ?case by (simp add: purge_def reach.start)
next
  case (snoc c cs)
  let ?s = "run init step cs" and ?t = "run init step (purge flows actor u cs)"
  have r: "(?s, ?t) \<in> reach (init, init) (pcmds flows actor u cmds) (pstep step)"
    and c: "c \<in> set cmds" using snoc by auto
  have pc: "(flows (actor c) u, c) \<in> set (pcmds flows actor u cmds)" using c by (auto simp: pcmds_def)
  show ?case
  proof (cases "flows (actor c) u")
    case True
    then have pu: "purge flows actor u (cs @ [c]) = purge flows actor u cs @ [c]" by (simp add: purge_def)
    show ?thesis
    proof (cases "step ?s c = None \<and> step ?t c = None")
      case True
      then show ?thesis using r by (simp add: pu dflt_def)
    next
      case False
      then have "pstep step (?s, ?t) (True, c) = Some (dflt ?s (step ?s c), dflt ?t (step ?t c))"
        by (auto simp: pstep_def split: option.splits)
      then show ?thesis using reach.succ[OF r] pc \<open>flows (actor c) u\<close> by (simp add: pu)
    qed
  next
    case False
    then have pu: "purge flows actor u (cs @ [c]) = purge flows actor u cs" by (simp add: purge_def)
    show ?thesis
    proof (cases "step ?s c")
      case None
      then show ?thesis using r by (simp add: pu dflt_def)
    next
      case (Some s')
      then have "pstep step (?s, ?t) (False, c) = Some (s', ?t)" by (simp add: pstep_def)
      then show ?thesis using reach.succ[OF r] pc False Some by (simp add: pu dflt_def)
    qed
  qed
qed

definition same_view :: "('d \<Rightarrow> 's \<Rightarrow> 'v) \<Rightarrow> 'd \<Rightarrow> 's \<times> 's \<Rightarrow> bool" where
  "same_view view u x = (view u (fst x) = view u (snd x))"

text \<open>The main theorem for separation: if the checker accepts the list of pairs for observer u,
  then for every sequence of commands, u sees the same as when the commands of the domains that
  may not influence it are left out.\<close>
theorem sep_sound:
  assumes "0 < n"
    and "\<forall>i < n. check_part (init, init) (pcmds flows actor u cmds) (pstep step) dec enc (same_view view u) n i ks"
    and "set cs \<subseteq> set cmds"
  shows "view u (run init step cs) = view u (run init step (purge flows actor u cs))"
  using check_sound[OF assms(1,2) pair_reach[OF assms(3)]] by (simp add: same_view_def)

section \<open>Secrets: the same commands, with other values in the second run\<close>

definition sstep :: "('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('c \<Rightarrow> 'c) \<Rightarrow> 's \<times> 's \<Rightarrow> 'c \<Rightarrow> ('s \<times> 's) option" where
  "sstep step vary x c = (let (s, t) = x in
     case (step s c, step t (vary c)) of (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (dflt s a, dflt t b))"

lemma secret_reach:
  "set cs \<subseteq> set cmds \<Longrightarrow> (run init step cs, run init step (map vary cs)) \<in> reach (init, init) cmds (sstep step vary)"
proof (induction cs rule: rev_induct)
  case Nil then show ?case by (simp add: reach.start)
next
  case (snoc c cs)
  let ?s = "run init step cs" and ?t = "run init step (map vary cs)"
  have r: "(?s, ?t) \<in> reach (init, init) cmds (sstep step vary)" and c: "c \<in> set cmds" using snoc by auto
  show ?case
  proof (cases "step ?s c = None \<and> step ?t (vary c) = None")
    case True then show ?thesis using r by (simp add: dflt_def)
  next
    case False
    then have "sstep step vary (?s, ?t) c = Some (dflt ?s (step ?s c), dflt ?t (step ?t (vary c)))"
      by (auto simp: sstep_def split: option.splits)
    then show ?thesis using reach.succ[OF r c] by simp
  qed
qed

definition same_views :: "('d \<Rightarrow> 's \<Rightarrow> 'v) \<Rightarrow> 'd list \<Rightarrow> 's \<times> 's \<Rightarrow> bool" where
  "same_views view us x = list_all (\<lambda>u. view u (fst x) = view u (snd x)) us"

theorem secret_sound:
  assumes "0 < n"
    and "\<forall>i < n. check_part (init, init) cmds (sstep step vary) dec enc (same_views view us) n i ks"
    and "set cs \<subseteq> set cmds" "u \<in> set us"
  shows "view u (run init step cs) = view u (run init step (map vary cs))"
  using check_sound[OF assms(1,2) secret_reach[OF assms(3)]] assms(4) by (simp add: same_views_def list_all_iff)

section \<open>The three checks, ready for a model\<close>

text \<open>Each model defines its start state, commands and step function, and dec, enc for its
  keys; the checks below then need no further proof.\<close>

definition inv_check :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('k::linorder \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'k) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'k list \<Rightarrow> bool" where
  "inv_check init cmds step dec enc good = check_part init cmds step dec enc good"

theorem inv_check_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv_check init cmds step dec enc good n i ks \<Longrightarrow> s \<in> reach init cmds step \<Longrightarrow> good s"
  unfolding inv_check_def by (rule check_sound)

definition sep_check :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow> ('c \<Rightarrow> 'd) \<Rightarrow>
    ('d \<Rightarrow> 's \<Rightarrow> 'v) \<Rightarrow> ('k::linorder \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'k) \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> bool" where
  "sep_check init cmds step flows actor view dec enc u =
     check_part (init, init) (pcmds flows actor u cmds) (pstep step) (map_prod dec dec) (map_prod enc enc) (same_view view u)"

theorem sep_check_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep_check init cmds step flows actor view dec enc u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init step cs) = view u (run init step (purge flows actor u cs))"
  unfolding sep_check_def by (rule sep_sound)

definition sec_check :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('c \<Rightarrow> 'c) \<Rightarrow> ('d \<Rightarrow> 's \<Rightarrow> 'v) \<Rightarrow> 'd list \<Rightarrow>
    ('k::linorder \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'k) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> bool" where
  "sec_check init cmds step vary view us dec enc =
     check_part (init, init) cmds (sstep step vary) (map_prod dec dec) (map_prod enc enc) (same_views view us)"

theorem sec_check_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec_check init cmds step vary view us dec enc n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow> u \<in> set us \<Longrightarrow>
   view u (run init step cs) = view u (run init step (map vary cs))"
  unfolding sec_check_def by (rule secret_sound)

section \<open>Keys: states as integers (not trusted, see above)\<close>

text \<open>A state is written as a list of digits, each below 256, and the list as one integer.\<close>
fun pack :: "nat list \<Rightarrow> integer" where
  "pack [] = 0"
| "pack (d # ds) = integer_of_nat d + 256 * pack ds"

fun unpack :: "nat \<Rightarrow> integer \<Rightarrow> nat list" where
  "unpack 0 k = []"
| "unpack (Suc n) k = nat_of_integer (k mod 256) # unpack n (k div 256)"

text \<open>Digits of small values: booleans, options, lists of fixed length.\<close>
definition dbool :: "bool \<Rightarrow> nat" where "dbool b = (if b then 1 else 0)"
definition dopt :: "('a \<Rightarrow> nat) \<Rightarrow> 'a option \<Rightarrow> nat" where
  "dopt f x = (case x of None \<Rightarrow> 0 | Some y \<Rightarrow> Suc (f y))"
definition gbool :: "nat \<Rightarrow> bool" where "gbool d = (d \<noteq> 0)"
definition gopt :: "(nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a option" where
  "gopt f d = (if d = 0 then None else Some (f (d - 1)))"

text \<open>Small sets of indices as bit masks, as in the Rust models.\<close>
definition has :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "has m i \<longleftrightarrow> odd (m div 2 ^ i)"
definition add :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "add m i = (if has m i then m else m + 2 ^ i)"
definition del :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "del m i = (if has m i then m - 2 ^ i else m)"

text \<open>The first index whose entry is None.\<close>
definition first_none :: "'a option list \<Rightarrow> nat option" where
  "first_none xs = find (\<lambda>i. xs ! i = None) [0..<length xs]"

text \<open>Reading a digit; 0 past the end.\<close>
definition dnth :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "dnth ds i = (if i < length ds then ds ! i else 0)"

end
