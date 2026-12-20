(* Symmetry: pods, and the slots of a pod, are interchangeable.

   1. A general theorem (locale cover): if every step of the real system is matched by a step
      from a representative, and the list holds a representative of the start and of every
      successor, then every reachable state has a representative in the list. Value classes,
      value patterns and symmetry are all ways to choose representatives.
   2. One theorem per command: renaming slots commutes with the step.
   3. Two checkers for lists reduced by symmetry, one for class states and one for pairs.
   The function that picks the renaming (pick) is a parameter: the theorems hold for every
   pick, because the checker tests that the renaming is valid. It is not trusted. *)

theory SymClasses
  imports PairClasses
begin

section \<open>The general theorem\<close>

text \<open>R s a: the list entry a represents the real state s. Q a b: b may stand for a.\<close>
locale cover =
  fixes start :: 's
    and nxt :: "'s \<Rightarrow> 'c \<Rightarrow> 's option"
    and nxt' :: "'a \<Rightarrow> 'd \<Rightarrow> 'a option"
    and cmds :: "'a \<Rightarrow> 'd list"
    and R :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and Q :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes edge: "R s a \<Longrightarrow> nxt s c = Some t \<Longrightarrow> \<exists>d \<in> set (cmds a). \<exists>b. nxt' a d = Some b \<and> R t b"
    and trans: "R s a \<Longrightarrow> Q a b \<Longrightarrow> R s b"
begin

inductive_set runs :: "'s set" where
  runs_start: "start \<in> runs"
| runs_step: "s \<in> runs \<Longrightarrow> nxt s c = Some t \<Longrightarrow> t \<in> runs"

definition accepted :: "'a set \<Rightarrow> bool" where
  "accepted L \<longleftrightarrow> (\<exists>a \<in> L. R start a) \<and>
     (\<forall>a \<in> L. \<forall>d \<in> set (cmds a). \<forall>b. nxt' a d = Some b \<longrightarrow> (\<exists>b' \<in> L. Q b b'))"

theorem complete:
  assumes L: "accepted L"
  shows "s \<in> runs \<Longrightarrow> \<exists>a \<in> L. R s a"
proof (induction rule: runs.induct)
  case runs_start
  then show ?case using L by (simp add: accepted_def)
next
  case (runs_step s c t)
  then obtain a where a: "a \<in> L" "R s a" by blast
  then obtain d b where d: "d \<in> set (cmds a)" "nxt' a d = Some b" "R t b"
    using edge[OF a(2) runs_step.hyps(2)] by blast
  then obtain b' where "b' \<in> L" "Q b b'" using L a(1) unfolding accepted_def by blast
  then show ?case using trans[OF d(3)] by blast
qed

end

section \<open>Renaming slots\<close>

abbreviation nslots :: "params \<Rightarrow> nat" where "nslots p \<equiv> pods p * slots p"

text \<open>m ! k is the old slot that is now at position k.\<close>
definition perm :: "nat list \<Rightarrow> 'v state \<Rightarrow> 'v state" where
  "perm m s = (map ((!) (fst s)) m, snd s)"

text \<open>A valid renaming moves every slot once and keeps the slots of a pod together.\<close>
definition valid :: "params \<Rightarrow> nat list \<Rightarrow> bool" where
  "valid p m \<longleftrightarrow> length m = nslots p \<and> distinct m \<and> list_all (\<lambda>x. x < nslots p) m \<and>
     list_all (\<lambda>k. list_all (\<lambda>l. (k div slots p = l div slots p) = (m ! k div slots p = m ! l div slots p))
       [0..<nslots p]) [0..<nslots p]"

lemma validD:
  assumes "valid p m"
  shows "length m = nslots p" "distinct m" "\<And>k. k < nslots p \<Longrightarrow> m ! k < nslots p"
    "\<And>k l. k < nslots p \<Longrightarrow> l < nslots p \<Longrightarrow>
       (m ! k div slots p = m ! l div slots p) = (k div slots p = l div slots p)"
  using assms by (auto simp: valid_def list_all_iff)

lemma valid_set:
  assumes "valid p m"
  shows "set m = {..<nslots p}"
proof -
  have "set m \<subseteq> {..<nslots p}" using assms by (auto simp: valid_def list_all_iff)
  moreover have "card (set m) = card {..<nslots p}" using assms by (simp add: valid_def distinct_card)
  ultimately show ?thesis by (intro card_subset_eq) simp_all
qed

lemma valid_at:
  assumes "valid p m" "f < nslots p"
  obtains k where "k < nslots p" "m ! k = f"
proof -
  have "f \<in> set m" using valid_set[OF assms(1)] assms(2) by simp
  then show ?thesis using that validD(1)[OF assms(1)] by (auto simp: in_set_conv_nth)
qed

lemma valid_id: "valid p [0..<nslots p]"
  by (auto simp: valid_def list_all_iff)

lemma perm_id: "length (fst s) = nslots p \<Longrightarrow> perm [0..<nslots p] s = s"
  using map_nth[of "fst s"] by (simp add: perm_def)

lemma valid_comp:
  assumes m: "valid p m" and m': "valid p m'"
  shows "valid p (map ((!) m) m')"
proof -
  note a = validD[OF m] and b = validD[OF m']
  have "inj_on ((!) m) (set m')"
    using a(1,2) valid_set[OF m'] by (auto simp: inj_on_def nth_eq_iff_index_eq)
  then show ?thesis using a b valid_set[OF m']
    by (auto simp: valid_def list_all_iff distinct_map)
qed

lemma perm_comp:
  assumes "valid p m" "valid p m'"
  shows "perm m' (perm m s) = perm (map ((!) m) m') s"
  using validD(1)[OF assms(1)] valid_set[OF assms(2)] by (auto simp: perm_def)

lemma perm_rename: "perm m (rename h s) = rename h (perm m s)"
  by (simp add: perm_def rename_def)

lemma perm_length: "valid p m \<Longrightarrow> length (fst (perm m s)) = nslots p"
  by (simp add: perm_def validD(1))

section \<open>Edge theorems for symmetry: one per command\<close>

fun reslot :: "nat \<Rightarrow> 'v cmd \<Rightarrow> 'v cmd" where
  "reslot k (Map f) = Map k" | "reslot k (Unmap f) = Unmap k" | "reslot k (Write f v) = Write k v"

lemma reslot_same [simp]: "reslot (cslot c) c = c" by (cases c) auto
lemma cslot_reslot [simp]: "cslot (reslot k c) = k" by (cases c) auto
lemma set_reslot [simp]: "set_cmd (reslot k c) = set_cmd c" by (cases c) auto

lemma perm_update:
  assumes "valid p m" "length fs = nslots p" "k < nslots p"
  shows "(map ((!) fs) m)[k := x] = map ((!) (fs[m ! k := x])) m"
proof (rule nth_equalityI)
  show "length ((map ((!) fs) m)[k := x]) = length (map ((!) (fs[m ! k := x])) m)" by simp
  fix i assume "i < length ((map ((!) fs) m)[k := x])"
  then have i: "i < nslots p" "i < length m" using validD(1)[OF assms(1)] by simp_all
  have "m ! i = m ! k \<longleftrightarrow> i = k"
    using validD(1,2)[OF assms(1)] i assms(3) by (simp add: nth_eq_iff_index_eq)
  then show "(map ((!) fs) m)[k := x] ! i = map ((!) (fs[m ! k := x])) m ! i"
    using i assms validD(3)[OF assms(1)] by (auto simp: nth_list_update)
qed

lemma used_perm:
  assumes v: "valid p m" and l: "length fs = nslots p" and k: "k < nslots p"
  shows "used p (map ((!) fs) m) k pg = used p fs (m ! k) pg"
proof
  assume "used p (map ((!) fs) m) k pg"
  then obtain g where "g < nslots p" "check_all p \<or> g div slots p = k div slots p" "fs ! (m ! g) = Some pg"
    using validD(1)[OF v] by (auto simp: used_def list_ex_iff)
  then show "used p fs (m ! k) pg"
    using validD(3,4)[OF v] k l by (auto simp: used_def list_ex_iff intro!: bexI[of _ "m ! g"])
next
  assume "used p fs (m ! k) pg"
  then obtain f where f: "f < nslots p" "check_all p \<or> f div slots p = m ! k div slots p" "fs ! f = Some pg"
    using l by (auto simp: used_def list_ex_iff)
  obtain g where "g < nslots p" "m ! g = f" using valid_at[OF v f(1)] .
  then show "used p (map ((!) fs) m) k pg"
    using f validD(1,4)[OF v] k by (auto simp: used_def list_ex_iff intro!: bexI[of _ g])
qed

lemma free_page_perm:
  assumes "valid p m" "length fs = nslots p" "k < nslots p"
  shows "free_page p (map ((!) fs) m) k = free_page p fs (m ! k)"
  by (simp add: free_page_def used_perm[OF assms])

theorem sym_map:
  assumes "valid p m" "length (fst s) = nslots p" "k < nslots p"
  shows "step p z (perm m s) (Map k) = map_option (perm m) (step p z s (Map (m ! k)))"
  using assms validD(1)[OF assms(1)] validD(3)[OF assms(1) assms(3)]
  by (cases s) (auto simp: perm_def free_page_perm perm_update split: option.split)

theorem sym_unmap:
  assumes "valid p m" "length (fst s) = nslots p" "k < nslots p"
  shows "step p z (perm m s) (Unmap k) = map_option (perm m) (step p z s (Unmap (m ! k)))"
  using assms validD(1)[OF assms(1)] validD(3)[OF assms(1) assms(3)]
  by (cases s) (auto simp: perm_def perm_update split: option.split)

theorem sym_write:
  assumes "valid p m" "length (fst s) = nslots p" "k < nslots p"
  shows "step p z (perm m s) (Write k v) = map_option (perm m) (step p z s (Write (m ! k) v))"
  using assms validD(1)[OF assms(1)] validD(3)[OF assms(1) assms(3)]
  by (cases s) (auto simp: perm_def split: option.split)

theorem sym_edge:
  assumes "valid p m" "length (fst s) = nslots p" "k < nslots p"
  shows "step p z (perm m s) (reslot k c) = map_option (perm m) (step p z s (reslot (m ! k) c))"
  by (cases c) (simp_all only: reslot.simps sym_map[OF assms] sym_unmap[OF assms] sym_write[OF assms])

lemma step_length: "step p z s c = Some t \<Longrightarrow> length (fst t) = length (fst s)"
  by (cases s; cases c) (auto split: if_splits option.splits)

section \<open>The properties do not depend on the names of slots\<close>

lemma no_double_perm:
  assumes v: "valid p m" and l: "length (fst s) = nslots p" and nd: "no_double (perm m s)"
  shows "no_double s"
proof -
  have "g = h \<or> fst s ! g = None \<or> fst s ! g \<noteq> fst s ! h" if gh: "g < nslots p" "h < nslots p" for g h
  proof -
    obtain i where i: "i < nslots p" "m ! i = g" using valid_at[OF v gh(1)] .
    obtain j where j: "j < nslots p" "m ! j = h" using valid_at[OF v gh(2)] .
    have "i = j \<or> fst s ! (m ! i) = None \<or> fst s ! (m ! i) \<noteq> fst s ! (m ! j)"
      using nd i(1) j(1) validD(1)[OF v] by (auto simp: no_double_def perm_def Let_def list_all_iff)
    then show ?thesis using i j by auto
  qed
  then show ?thesis using l by (auto simp: no_double_def Let_def list_all_iff)
qed

lemma free_clear_perm:
  assumes "valid p m" "length (fst s) = nslots p"
  shows "free_clear q (perm m s) = free_clear q s"
proof -
  have "set (map ((!) (fst s)) m) = set (fst s)"
  proof -
    have "set (map ((!) (fst s)) m) = (!) (fst s) ` {..<length (fst s)}"
      using valid_set[OF assms(1)] assms(2) by simp
    also have "\<dots> = set (fst s)" by (auto simp: set_conv_nth)
    finally show ?thesis .
  qed
  then show ?thesis by (simp add: free_clear_def perm_def)
qed

section \<open>Checker 1: class states, reduced by symmetry\<close>

definition reps :: "params \<Rightarrow> cls state \<Rightarrow> cls state \<Rightarrow> bool" where
  "reps p a b \<longleftrightarrow> length (fst a) = nslots p \<and> (\<exists>m. valid p m \<and> b = perm m a)"

lemma init_length [simp]: "length (fst (init p z)) = nslots p"
  by (simp add: init_def)

interpretation cls: cover "init p (0::nat)" "step p 0" "step p Zero" "\<lambda>a. all_cmds (nslots p)"
  "\<lambda>s a. reps p (rename class_of s) a" "reps p" for p
proof (unfold_locales, goal_cases)
  case (1 s a c t)
  then obtain m where l: "length (fst s) = nslots p" and v: "valid p m" and a: "a = perm m (rename class_of s)"
    by (auto simp: reps_def rename_def)
  have "cslot c < nslots p" using step_slot[OF 1(2)] l by simp
  then obtain k where k: "k < nslots p" "m ! k = cslot c" using valid_at[OF v] by blast
  let ?d = "reslot k (map_cmd class_of c)"
  have r: "reslot (m ! k) (map_cmd class_of c) = map_cmd class_of c" using k by (cases c) auto
  have "step p Zero (rename class_of s) (map_cmd class_of c) = Some (rename class_of t)"
    using edge[of p class_of 0 s c] 1(2) by (simp add: class_of_def)
  then have b: "step p Zero a ?d = Some (perm m (rename class_of t))"
    using sym_edge[OF v _ k(1), of "rename class_of s" Zero "map_cmd class_of c"] l r
    by (simp add: a rename_def)
  have "?d \<in> set (all_cmds (nslots p))"
    by (rule all_cmds_complete[OF b]) (simp add: a perm_length[OF v])
  moreover have "reps p (rename class_of t) (perm m (rename class_of t))"
    using step_length[OF 1(2)] l v by (auto simp: reps_def rename_def)
  ultimately show ?case using b by blast
next
  case (2 s a b)
  then obtain m m' where l: "length (fst (rename class_of s)) = nslots p"
    and v: "valid p m" "valid p m'" and e: "a = perm m (rename class_of s)" "b = perm m' a"
    by (auto simp: reps_def)
  have "b = perm (map ((!) m) m') (rename class_of s)" unfolding e by (rule perm_comp[OF v])
  then show ?case using l valid_comp[OF v] unfolding reps_def by blast
qed

lemma reach_runs: "s \<in> reach p 0 \<Longrightarrow> s \<in> cls.runs p"
  by (induction rule: reach.induct) (auto intro: cls.runs_start cls.runs_step)

definition check_sym :: "(cls state \<Rightarrow> nat list) \<Rightarrow> params \<Rightarrow> cls state list \<Rightarrow> bool" where
  "check_sym pick p xs = (let t = RBT.bulkload (map (\<lambda>x. (x, ())) xs);
                              mem = (\<lambda>y. RBT.lookup t y \<noteq> None) in
     mem (init p Zero) \<and>
     list_all (\<lambda>x. good p x \<and>
       list_all (\<lambda>c. case step p Zero x c of None \<Rightarrow> True
                    | Some y \<Rightarrow> (let m = pick y in valid p m \<and> mem (perm m y))) (all_cmds (nslots p))) xs)"

lemma bulk_mem: "RBT.lookup (RBT.bulkload (map (\<lambda>x. (x, ())) xs)) y \<noteq> None \<longleftrightarrow> y \<in> set xs"
  by (auto simp: lookup_bulkload map_of_eq_None_iff image_iff)

theorem sym_certificate_sound:
  assumes chk: "check_sym pick p xs" and s: "s \<in> reach p (0::nat)"
  shows "no_double s \<and> free_clear (\<lambda>v. v = 0) s"
proof -
  have ini: "init p Zero \<in> set xs" using chk unfolding check_sym_def Let_def bulk_mem by blast
  have gd: "good p x" if "x \<in> set xs" for x
    using chk that unfolding check_sym_def Let_def bulk_mem list_all_iff by blast
  have cl: "case step p Zero x c of None \<Rightarrow> True | Some y \<Rightarrow> valid p (pick y) \<and> perm (pick y) y \<in> set xs"
    if "x \<in> set xs" "c \<in> set (all_cmds (nslots p))" for x c
    using chk that unfolding check_sym_def Let_def bulk_mem list_all_iff by blast
  have "cls.accepted p (set xs)"
    unfolding cls.accepted_def
  proof (intro conjI ballI allI impI)
    have "rename class_of (init p 0) = init p Zero" by (simp add: rename_def init_def class_of_def)
    then have "reps p (rename class_of (init p 0)) (init p Zero)"
      using valid_id[of p] perm_id[of "init p Zero" p] by (auto simp: reps_def intro!: exI[of _ "[0..<nslots p]"])
    then show "\<exists>a\<in>set xs. reps p (rename class_of (init p 0)) a" using ini by blast
  next
    fix a d b assume a: "a \<in> set xs" and d: "d \<in> set (all_cmds (nslots p))" and b: "step p Zero a d = Some b"
    have "length (fst b) = nslots p" using gd[OF a] step_length[OF b] by (simp add: good_def)
    then show "\<exists>b'\<in>set xs. reps p b b'" using cl[OF a d] b by (auto simp: reps_def)
  qed
  then obtain a where a: "a \<in> set xs" "reps p (rename class_of s) a"
    using cls.complete[OF _ reach_runs[OF s]] by blast
  then obtain m where l: "length (fst s) = nslots p" and v: "valid p m" and e: "a = perm m (rename class_of s)"
    by (auto simp: reps_def rename_def)
  have l': "length (fst (rename class_of s)) = nslots p" using l by (simp add: rename_def)
  have g: "no_double a" "free_clear (\<lambda>c. c = Zero) a" using gd[OF a(1)] by (simp_all add: good_def)
  have "no_double s" using no_double_perm[OF v l'] g(1) by (simp add: e)
  moreover have "free_clear (\<lambda>v. v = 0) s"
    by (rule free_clear_rename[where h = class_of and is_clear' = "\<lambda>c. c = Zero"])
       (use g(2) free_clear_perm[OF v l'] in \<open>auto simp: e class_of_def split: if_splits\<close>)
  ultimately show ?thesis by simp
qed

section \<open>Pairs of runs: one renaming for both runs, the observing pod keeps its place\<close>

definition pperm :: "nat list \<Rightarrow> 'v pair \<Rightarrow> 'v pair" where
  "pperm m x = (perm m (fst x), perm m (snd x))"

definition pvalid :: "params \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "pvalid p u m \<longleftrightarrow> valid p m \<and> list_all (\<lambda>k. (m ! k div slots p = u) = (k div slots p = u)) [0..<nslots p]"

lemma pvalidD:
  assumes "pvalid p u m"
  shows "valid p m" "\<And>k. k < nslots p \<Longrightarrow> (m ! k div slots p = u) = (k div slots p = u)"
  using assms by (auto simp: pvalid_def list_all_iff)

lemma pvalid_comp:
  assumes m: "pvalid p u m" and m': "pvalid p u m'"
  shows "pvalid p u (map ((!) m) m')"
  unfolding pvalid_def list_all_iff
proof (intro conjI ballI)
  note v = pvalidD(1)[OF m] and v' = pvalidD(1)[OF m']
  show "valid p (map ((!) m) m')" by (rule valid_comp[OF v v'])
  fix k assume "k \<in> set [0..<nslots p]"
  then have k: "k < nslots p" by simp
  have "map ((!) m) m' ! k = m ! (m' ! k)" using k validD(1)[OF v'] by simp
  then show "(map ((!) m) m' ! k div slots p = u) = (k div slots p = u)"
    using pvalidD(2)[OF m validD(3)[OF v' k]] pvalidD(2)[OF m' k] by simp
qed

abbreviation plen :: "params \<Rightarrow> 'v pair \<Rightarrow> bool" where
  "plen p x \<equiv> length (fst (fst x)) = nslots p \<and> length (fst (snd x)) = nslots p"

lemma actor_reslot [simp]: "actor p (reslot k c) = k div slots p"
  by (simp add: actor_def)

theorem sym_pedge:
  assumes v: "pvalid p u m" and l: "plen p x" and k: "k < nslots p"
  shows "pstep p u z (pperm m x) (reslot k c) = map_option (pperm m) (pstep p u z x (reslot (m ! k) c))"
proof -
  obtain s t where x: "x = (s, t)" by (cases x)
  have s: "length (fst s) = nslots p" and t: "length (fst t) = nslots p" using l by (simp_all add: x)
  show ?thesis
    using sym_edge[OF pvalidD(1)[OF v] s k, of z c] sym_edge[OF pvalidD(1)[OF v] t k, of z c] pvalidD(2)[OF v k]
    by (cases "step p z s (reslot (m ! k) c)"; cases "step p z t (reslot (m ! k) c)")
       (auto simp: pstep_def pperm_def x dflt_def Let_def)
qed

lemma pstep_length: "pstep p u z x c = Some y \<Longrightarrow> plen p x \<Longrightarrow> plen p y"
  using step_length[of p z "fst x" c] step_length[of p z "snd x" c]
  by (cases "step p z (fst x) c"; cases "step p z (snd x) c")
     (auto simp: pstep_def dflt_def Let_def split: if_splits)

lemma vals_pperm [simp]: "vals (pperm m x) = vals x"
  by (simp add: vals_def pperm_def perm_def)

lemma pperm_prename: "pperm m (prename h x) = prename h (pperm m x)"
  by (simp add: pperm_def prename_def perm_rename)

lemma pperm_comp: "valid p m \<Longrightarrow> valid p m' \<Longrightarrow> pperm m' (pperm m x) = pperm (map ((!) m) m') x"
  by (simp add: pperm_def perm_comp)

text \<open>a represents x: the same pair up to the names of slots and of values.\<close>
definition preps :: "params \<Rightarrow> nat \<Rightarrow> nat pair \<Rightarrow> nat pair \<Rightarrow> bool" where
  "preps p u x a \<longleftrightarrow> plen p x \<and>
     (\<exists>m h. pvalid p u m \<and> inj_on h (insert 0 (set (vals x))) \<and> h 0 = 0 \<and> a = prename h (pperm m x))"

definition top :: "nat pair \<Rightarrow> nat" where
  "top x = fold max (vals x) 0"

lemma fold_max: "v \<le> fold max xs (a::nat) \<longleftrightarrow> v \<le> a \<or> (\<exists>x \<in> set xs. v \<le> x)"
  by (induction xs arbitrary: a) (auto simp: le_max_iff_disj)

lemma top_le: "v \<in> insert 0 (set (vals x)) \<Longrightarrow> v \<le> top x"
  unfolding top_def fold_max by auto

interpretation pr: cover "(init p (0::nat), init p 0)" "pstep p u 0" "pstep p u 0"
  "\<lambda>a. pcmds (nslots p) (Suc (top a))" "preps p u" "preps p u" for p u
proof (unfold_locales, goal_cases)
  case (1 x a c y)
  then obtain m h where l: "plen p x" and v: "pvalid p u m" and inj: "inj_on h (insert 0 (set (vals x)))"
    and h0: "h 0 = 0" and a: "a = prename h (pperm m x)" by (auto simp: preps_def)
  let ?A = "insert 0 (set (vals x))"
  let ?F = "Suc (top a)"
  define g where "g w = (if w \<in> ?A then h w else ?F)" for w
  have ha: "h w \<le> top a" if "w \<in> ?A" for w
    using that h0 by (intro top_le) (auto simp: a vals_prename)
  have g0: "g 0 = 0" by (simp add: g_def h0)
  have ga: "prename g (pperm m x) = a"
    unfolding a by (rule prename_cong) (simp add: g_def)
  have g_le: "g w \<le> ?F" for w using ha[of w] by (auto simp: g_def)
  have ginj: "inj_on g (insert 0 (set (vals x) \<union> set_cmd c))"
  proof (rule inj_onI)
    fix w w' assume w: "w \<in> insert 0 (set (vals x) \<union> set_cmd c)"
      and w': "w' \<in> insert 0 (set (vals x) \<union> set_cmd c)" and e: "g w = g w'"
    show "w = w'"
    proof (cases "w \<in> ?A"; cases "w' \<in> ?A")
      assume "w \<in> ?A" "w' \<in> ?A"
      then show ?thesis using e inj_onD[OF inj] by (simp add: g_def)
    next
      assume b: "w \<in> ?A" "w' \<notin> ?A"
      then show ?thesis using e ha[OF b(1)] by (simp add: g_def)
    next
      assume b: "w \<notin> ?A" "w' \<in> ?A"
      then show ?thesis using e ha[OF b(2)] by (simp add: g_def)
    next
      assume "w \<notin> ?A" "w' \<notin> ?A"
      then show ?thesis using w w' set_cmd_single by auto
    qed
  qed
  have "cslot c < nslots p" using pstep_slot[OF 1(2)] l by simp
  then obtain k where k: "k < nslots p" "m ! k = cslot c" using valid_at[OF pvalidD(1)[OF v]] by blast
  let ?d = "map_cmd g (reslot k c)"
  have "pstep p u 0 (pperm m x) (reslot k c) = Some (pperm m y)"
    using sym_pedge[OF v l k(1), of 0 c] 1(2) by (simp add: k(2))
  then have b: "pstep p u 0 a ?d = Some (prename g (pperm m y))"
    using pedge[of p u g 0 "pperm m x" "reslot k c"] by (simp add: g0 ga)
  have "cslot ?d = k" by (cases c) auto
  then have "?d \<in> set (pcmds (nslots p) ?F)"
    using k(1) g_le by (auto simp: pcmds_mem cmd.set_map)
  moreover have "preps p u y (prename g (pperm m y))"
  proof -
    have "inj_on g (insert 0 (set (vals y)))"
      by (rule inj_on_subset[OF ginj]) (use pstep_vals[OF 1(2)] in auto)
    then show ?thesis using pstep_length[OF 1(2) l] v g0 unfolding preps_def by blast
  qed
  ultimately show ?case using b by blast
next
  case (2 x a b)
  then obtain m h where l: "plen p x" and v: "pvalid p u m" and inj: "inj_on h (insert 0 (set (vals x)))"
    and h0: "h 0 = 0" and a: "a = prename h (pperm m x)" by (auto simp: preps_def)
  from 2 obtain m' h' where v': "pvalid p u m'" and inj': "inj_on h' (insert 0 (set (vals a)))"
    and h0': "h' 0 = 0" and b: "b = prename h' (pperm m' a)" by (auto simp: preps_def)
  have "insert 0 (set (vals a)) = h ` insert 0 (set (vals x))" by (simp add: a vals_prename h0)
  then have "inj_on (h' \<circ> h) (insert 0 (set (vals x)))" using comp_inj_on[OF inj] inj' by simp
  moreover have "b = prename (h' \<circ> h) (pperm (map ((!) m) m') x)"
    by (simp add: b a pperm_prename prename_comp pperm_comp[OF pvalidD(1)[OF v] pvalidD(1)[OF v']])
  moreover have "(h' \<circ> h) 0 = 0" by (simp add: h0 h0')
  ultimately show ?case using l pvalid_comp[OF v v'] unfolding preps_def by blast
qed

lemma preach_runs: "x \<in> preach p u 0 \<Longrightarrow> x \<in> pr.runs p u"
  by (induction rule: preach.induct) (auto intro: pr.runs_start pr.runs_step)

section \<open>Checker 2: pairs, reduced by value patterns and symmetry\<close>

definition pcheck_sym :: "(nat pair \<Rightarrow> nat list) \<Rightarrow> params \<Rightarrow> nat \<Rightarrow> nat pair list \<Rightarrow> bool" where
  "pcheck_sym pick p u xs = (let t = RBT.bulkload (map (\<lambda>x. (x, ())) xs);
                                 mem = (\<lambda>y. RBT.lookup t y \<noteq> None) in
     u < pods p \<and> mem (init p 0, init p 0) \<and>
     list_all (\<lambda>x. plen p x \<and> view p u (fst x) = view p u (snd x) \<and>
       list_all (\<lambda>c. case pstep p u 0 x c of None \<Rightarrow> True
                    | Some y \<Rightarrow> (let m = pick y in pvalid p u m \<and> mem (canon (pperm m y))))
         (pcmds (nslots p) (Suc (top x)))) xs)"

definition sees :: "'v state \<Rightarrow> nat \<Rightarrow> 'v option" where
  "sees s g = (case fst s ! g of None \<Rightarrow> None | Some m \<Rightarrow> if m < length (snd s) then Some (snd s ! m) else None)"

lemma view_sees: "view p u s = view p u t \<longleftrightarrow> (\<forall>g \<in> {u * slots p..<u * slots p + slots p}. sees s g = sees t g)"
  by (auto simp: view_def sees_def)

lemma block: "g \<in> {u * slots p..<u * slots p + slots p} \<longleftrightarrow> 0 < slots p \<and> g div slots p = u"
proof (cases "slots p = 0")
  case False
  then have "g div slots p = u \<longleftrightarrow> u * slots p \<le> g \<and> g < Suc u * slots p"
    using div_nat_eqI[of "slots p" u g] div_times_less_eq_dividend[of g "slots p"]
      dividend_less_div_times[of "slots p" g] by (auto simp: mult.commute)
  then show ?thesis using False by (simp add: add.commute)
qed simp

lemma view_perm:
  assumes v: "pvalid p u m" and u: "u < pods p"
    and e: "view p u (perm m s) = view p u (perm m t)"
  shows "view p u s = view p u t"
  unfolding view_sees
proof
  fix g assume g: "g \<in> {u * slots p..<u * slots p + slots p}"
  have "u * slots p + slots p \<le> nslots p" using u by (metis Suc_leI add.commute mult_Suc mult_le_mono1)
  then have "g < nslots p" using g by auto
  then obtain k where k: "k < nslots p" "m ! k = g" using valid_at[OF pvalidD(1)[OF v]] by blast
  then have "k \<in> {u * slots p..<u * slots p + slots p}" using g pvalidD(2)[OF v k(1)] unfolding block by simp
  then have "sees (perm m s) k = sees (perm m t) k" using e unfolding view_sees by blast
  then show "sees s g = sees t g"
    using k validD(1)[OF pvalidD(1)[OF v]] by (simp add: sees_def perm_def cong: option.case_cong if_cong)
qed

lemma view_prename:
  assumes inj: "inj_on h (set (vals x))" and e: "view p u (fst (prename h x)) = view p u (snd (prename h x))"
  shows "view p u (fst x) = view p u (snd x)"
proof -
  have "inj_on (map_option h) (set (view p u (fst x)) \<union> set (view p u (snd x)))"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> set (view p u (fst x)) \<union> set (view p u (snd x))"
      and b: "b \<in> set (view p u (fst x)) \<union> set (view p u (snd x))" and ab: "map_option h a = map_option h b"
    show "a = b"
    proof (cases a; cases b)
      fix v w assume av: "a = Some v" and bw: "b = Some w"
      have "v \<in> set (vals x)" "w \<in> set (vals x)" using a b av bw by (auto simp: vals_def dest: view_vals)
      then show ?thesis using ab av bw inj_onD[OF inj] by simp
    qed (use ab in auto)
  qed
  moreover have "map (map_option h) (view p u (fst x)) = map (map_option h) (view p u (snd x))"
    using e by (simp add: prename_def view_rename)
  ultimately show ?thesis using inj_on_map_eq_map by blast
qed

theorem sym_pair_certificate_sound:
  assumes chk: "pcheck_sym pick p u xs" and x: "x \<in> preach p u (0::nat)"
  shows "view p u (fst x) = view p u (snd x)"
proof -
  have u: "u < pods p" and ini: "(init p 0, init p 0) \<in> set xs"
    using chk unfolding pcheck_sym_def Let_def bulk_mem by blast+
  have ok: "plen p a \<and> view p u (fst a) = view p u (snd a)" if "a \<in> set xs" for a
    using chk that unfolding pcheck_sym_def Let_def bulk_mem list_all_iff by blast
  have cl: "case pstep p u 0 a c of None \<Rightarrow> True
      | Some y \<Rightarrow> pvalid p u (pick y) \<and> canon (pperm (pick y) y) \<in> set xs"
    if "a \<in> set xs" "c \<in> set (pcmds (nslots p) (Suc (top a)))" for a c
    using chk that unfolding pcheck_sym_def Let_def bulk_mem list_all_iff by blast
  have "pr.accepted p u (set xs)"
    unfolding pr.accepted_def
  proof (intro conjI ballI allI impI)
    have "pvalid p u [0..<nslots p]" using valid_id[of p] by (auto simp: pvalid_def list_all_iff)
    moreover have "pperm [0..<nslots p] (init p 0, init p 0) = (init p (0::nat), init p 0)"
      by (simp add: pperm_def perm_id)
    moreover have "prename id (init p (0::nat), init p 0) = (init p 0, init p 0)"
      by (simp add: prename_def rename_def)
    ultimately have "preps p u (init p 0, init p 0) (init p 0, init p 0)"
      unfolding preps_def by (intro conjI exI[of _ "[0..<nslots p]"] exI[of _ id]) simp_all
    then show "\<exists>a\<in>set xs. preps p u (init p 0, init p 0) a" using ini by blast
  next
    fix a d b assume a: "a \<in> set xs" and d: "d \<in> set (pcmds (nslots p) (Suc (top a)))"
      and b: "pstep p u 0 a d = Some b"
    let ?m = "pick b"
    have c: "pvalid p u ?m" "canon (pperm ?m b) \<in> set xs" using cl[OF a d] b by auto
    have "plen p b" using pstep_length[OF b] ok[OF a] by blast
    moreover have "inj_on (relabel (pperm ?m b)) (insert 0 (set (vals b)))"
      using relabel_inj[of "pperm ?m b"] by simp
    moreover have "relabel (pperm ?m b) 0 = 0" by (simp add: relabel_def)
    ultimately have "preps p u b (canon (pperm ?m b))" using c(1) unfolding preps_def canon_def by blast
    then show "\<exists>b'\<in>set xs. preps p u b b'" using c(2) by blast
  qed
  then obtain a where a: "a \<in> set xs" "preps p u x a" using pr.complete[OF _ preach_runs[OF x]] by blast
  then obtain m h where v: "pvalid p u m" and inj: "inj_on h (insert 0 (set (vals x)))"
    and e: "a = prename h (pperm m x)" by (auto simp: preps_def)
  have "inj_on h (set (vals (pperm m x)))" using inj by (auto intro: inj_on_subset)
  then have "view p u (fst (pperm m x)) = view p u (snd (pperm m x))"
    using view_prename[of h "pperm m x" p u] ok[OF a(1)] by (simp add: e)
  then show ?thesis using view_perm[OF v u] by (simp add: pperm_def)
qed

section \<open>The renaming the GPU uses (not trusted, nothing is proven about it)\<close>

text \<open>Slots sorted within each pod, then the pods, both descending. For pairs, pod u stays.\<close>
definition sort_slots :: "params \<Rightarrow> (nat \<Rightarrow> 'k::linorder) \<Rightarrow> nat option \<Rightarrow> nat list" where
  "sort_slots p key fixed =
     (let blk = map (\<lambda>q. let b = rev (sort_key key [q * slots p..<q * slots p + slots p]) in (map key b, b))
                  [0..<pods p];
          others = (case fixed of None \<Rightarrow> blk | Some u \<Rightarrow> take u blk @ drop (Suc u) blk);
          srt = rev (sort_key fst others)
      in concat (map snd (case fixed of None \<Rightarrow> srt | Some u \<Rightarrow> take u srt @ blk ! u # drop u srt)))"

definition pick_state :: "params \<Rightarrow> cls state \<Rightarrow> nat list" where
  "pick_state p s = sort_slots p ((!) (fst s)) None"

definition pick_pair :: "params \<Rightarrow> nat \<Rightarrow> nat pair \<Rightarrow> nat list" where
  "pick_pair p u x = sort_slots p (\<lambda>g. (fst (fst x) ! g, fst (snd x) ! g)) (Some u)"

definition check_sym_packed :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> integer list \<Rightarrow> bool" where
  "check_sym_packed np ns npg w sc ca xs =
     (let p = \<lparr>pods = nat_of_integer np, slots = nat_of_integer ns, pages = nat_of_integer npg,
               wipe = w, scrub = sc, check_all = ca\<rparr>
      in check_sym (pick_state p) p (map (decode p \<circ> nat_of_integer) xs))"

definition pcheck_sym_packed :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> integer \<Rightarrow>
    integer \<Rightarrow> integer list \<Rightarrow> bool" where
  "pcheck_sym_packed np ns npg w sc ca vb u xs =
     (let p = \<lparr>pods = nat_of_integer np, slots = nat_of_integer ns, pages = nat_of_integer npg,
               wipe = w, scrub = sc, check_all = ca\<rparr>;
          b = nat_of_integer vb; o' = nat_of_integer u
      in pcheck_sym (pick_pair p o') p o'
           (map (\<lambda>k. let n = nat_of_integer k in (decode_vals p b (n mod 2 ^ 32), decode_vals p b (n div 2 ^ 32))) xs))"

export_code check_packed pcheck_packed check_sym_packed pcheck_sym_packed
  in SML module_name PageClasses file_prefix page_classes

end
