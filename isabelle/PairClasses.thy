(* Separation on the class graph: pairs of runs with values of any size.

   Pod u must not tell whether other pods acted: run 1 does all commands, run 2 only u's.
   A pair is stored by its pattern of equal values: values renamed in order of first
   appearance, 0 kept (canon). Proven here:
   - pedge: renaming values commutes with the pair step (from the edge theorems);
   - canon_rename: two pairs with the same pattern have the same canonical form;
   - pair_certificate_sound: if pcheck accepts a list, pod u sees the same in both runs in
     every reachable pair, for values of any size. *)

theory PairClasses
  imports PageClasses
begin

section \<open>Pairs of runs\<close>

fun cslot :: "'v cmd \<Rightarrow> nat" where
  "cslot (Map f) = f" | "cslot (Unmap f) = f" | "cslot (Write f v) = f"

definition actor :: "params \<Rightarrow> 'v cmd \<Rightarrow> nat" where
  "actor p c = cslot c div slots p"

type_synonym 'v pair = "'v state \<times> 'v state"

definition dflt :: "'a \<Rightarrow> 'a option \<Rightarrow> 'a" where
  "dflt a r = (case r of None \<Rightarrow> a | Some b \<Rightarrow> b)"

text \<open>Commands of u run in both runs, all others only in run 1. Must match pair_step in
  src/packed.rs: a command of u that fails in one run leaves that run unchanged.\<close>
definition pstep :: "params \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v pair \<Rightarrow> 'v cmd \<Rightarrow> 'v pair option" where
  "pstep p u z x c =
     (if actor p c = u then
        (let a = step p z (fst x) c; b = step p z (snd x) c in
         if a = None \<and> b = None then None else Some (dflt (fst x) a, dflt (snd x) b))
      else map_option (\<lambda>s. (s, snd x)) (step p z (fst x) c))"

inductive_set preach :: "params \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v pair set" for p u z where
  preach_init: "(init p z, init p z) \<in> preach p u z"
| preach_step: "x \<in> preach p u z \<Longrightarrow> pstep p u z x c = Some y \<Longrightarrow> y \<in> preach p u z"

text \<open>What pod u sees: for each of its slots, nothing, or the content of the mapped page.\<close>
definition view :: "params \<Rightarrow> nat \<Rightarrow> 'v state \<Rightarrow> 'v option list" where
  "view p u s = map (\<lambda>g. case fst s ! g of None \<Rightarrow> None
                       | Some m \<Rightarrow> if m < length (snd s) then Some (snd s ! m) else None)
                  [u * slots p..<u * slots p + slots p]"

definition prename :: "('v \<Rightarrow> 'w) \<Rightarrow> 'v pair \<Rightarrow> 'w pair" where
  "prename h x = (rename h (fst x), rename h (snd x))"

section \<open>Renaming values commutes with the pair step\<close>

lemma actor_map [simp]: "actor p (map_cmd h c) = actor p c"
  by (cases c) (simp_all add: actor_def)

theorem pedge: "pstep p u (h z) (prename h x) (map_cmd h c) = map_option (prename h) (pstep p u z x c)"
proof -
  obtain s t where x: "x = (s, t)" by (cases x)
  show ?thesis
    using edge[of p h z s c] edge[of p h z t c]
    by (cases "step p z s c"; cases "step p z t c")
       (auto simp: pstep_def prename_def x dflt_def Let_def)
qed

section \<open>The pattern of equal values\<close>

definition vals :: "nat pair \<Rightarrow> nat list" where
  "vals x = snd (fst x) @ snd (snd x)"

text \<open>Keeps the first appearance of each value.\<close>
fun nub :: "'a list \<Rightarrow> 'a list" where
  "nub [] = []"
| "nub (a # xs) = a # nub (filter (\<lambda>y. y \<noteq> a) xs)"

lemma set_nub [simp]: "set (nub xs) = set xs"
  by (induction xs rule: nub.induct) auto

lemma nub_map: "inj_on h (set xs) \<Longrightarrow> nub (map h xs) = map h (nub xs)"
proof (induction xs rule: nub.induct)
  case 1
  then show ?case by simp
next
  case (2 a xs)
  have "filter (\<lambda>y. y \<noteq> h a) (map h xs) = map h (filter (\<lambda>y. y \<noteq> a) xs)"
    using "2.prems" by (induction xs) (auto simp: inj_on_def)
  moreover have "inj_on h (set (filter (\<lambda>y. y \<noteq> a) xs))"
    using "2.prems" by (auto intro: inj_on_subset)
  ultimately show ?case using "2.IH" by simp
qed

fun idx :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "idx [] v = 0"
| "idx (a # xs) v = (if a = v then 0 else Suc (idx xs v))"

lemma idx_less: "v \<in> set xs \<Longrightarrow> idx xs v < length xs"
  by (induction xs) auto

lemma idx_inj: "v \<in> set xs \<Longrightarrow> w \<in> set xs \<Longrightarrow> idx xs v = idx xs w \<Longrightarrow> v = w"
  by (induction xs) (auto split: if_splits)

lemma idx_map: "inj_on h (set xs) \<Longrightarrow> v \<in> set xs \<Longrightarrow> idx (map h xs) (h v) = idx xs v"
  by (induction xs) (auto simp: inj_on_def)

definition firsts :: "nat pair \<Rightarrow> nat list" where
  "firsts x = nub (filter (\<lambda>v. v \<noteq> 0) (vals x))"

definition relabel :: "nat pair \<Rightarrow> nat \<Rightarrow> nat" where
  "relabel x v = (if v = 0 then 0 else Suc (idx (firsts x) v))"

definition canon :: "nat pair \<Rightarrow> nat pair" where
  "canon x = prename (relabel x) x"

lemma set_firsts: "set (firsts x) = {v \<in> set (vals x). v \<noteq> 0}"
  by (auto simp: firsts_def)

lemma relabel_inj: "inj_on (relabel x) (insert 0 (set (vals x)))"
proof (rule inj_onI)
  fix v w assume v: "v \<in> insert 0 (set (vals x))" and w: "w \<in> insert 0 (set (vals x))"
    and e: "relabel x v = relabel x w"
  show "v = w"
  proof (cases "v = 0 \<or> w = 0")
    case True
    then show ?thesis using e by (auto simp: relabel_def split: if_splits)
  next
    case False
    then have "v \<in> set (firsts x)" "w \<in> set (firsts x)" using v w by (auto simp: set_firsts)
    moreover have "idx (firsts x) v = idx (firsts x) w" using e False by (simp add: relabel_def)
    ultimately show ?thesis by (rule idx_inj)
  qed
qed

lemma relabel_le: "v \<in> set (vals x) \<Longrightarrow> relabel x v \<le> length (firsts x)"
  using idx_less[of v "firsts x"] by (auto simp: relabel_def set_firsts Suc_le_eq)

lemma vals_prename: "vals (prename h x) = map h (vals x)"
  by (simp add: vals_def prename_def rename_def)

lemma filter_map_nz:
  "(\<And>v. v \<in> set xs \<Longrightarrow> h v = 0 \<longleftrightarrow> v = 0) \<Longrightarrow>
   filter (\<lambda>v. v \<noteq> 0) (map h xs) = map h (filter (\<lambda>v. v \<noteq> 0) (xs :: nat list))"
  by (induction xs) auto

lemma firsts_rename:
  assumes inj: "inj_on h (insert 0 (set (vals x)))" and h0: "h 0 = 0"
  shows "firsts (prename h x) = map h (firsts x)"
proof -
  have nz: "v \<in> set (vals x) \<Longrightarrow> h v = 0 \<longleftrightarrow> v = 0" for v
    using inj h0 by (auto simp: inj_on_def)
  have "filter (\<lambda>v. v \<noteq> 0) (map h (vals x)) = map h (filter (\<lambda>v. v \<noteq> 0) (vals x))"
    using nz filter_map_nz[of "vals x" h] by blast
  moreover have "inj_on h (set (filter (\<lambda>v. v \<noteq> 0) (vals x)))"
    using inj by (auto intro: inj_on_subset)
  ultimately show ?thesis by (simp add: firsts_def vals_prename nub_map)
qed

lemma rename_cong: "(\<And>v. v \<in> set (snd s) \<Longrightarrow> f v = g v) \<Longrightarrow> rename f s = rename g s"
  by (simp add: rename_def)

lemma prename_cong: "(\<And>v. v \<in> set (vals x) \<Longrightarrow> f v = g v) \<Longrightarrow> prename f x = prename g x"
  by (auto simp: prename_def vals_def intro!: rename_cong)

lemma prename_comp: "prename f (prename h x) = prename (f \<circ> h) x"
  by (simp add: prename_def rename_def)

theorem canon_rename:
  assumes inj: "inj_on h (insert 0 (set (vals x)))" and h0: "h 0 = 0"
  shows "canon (prename h x) = canon x"
proof -
  have "relabel (prename h x) (h v) = relabel x v" if v: "v \<in> set (vals x)" for v
  proof (cases "v = 0")
    case True
    then show ?thesis by (simp add: relabel_def h0)
  next
    case False
    then have "h v \<noteq> 0" using inj h0 v by (auto simp: inj_on_def)
    moreover have "inj_on h (set (firsts x))" using inj by (auto simp: set_firsts intro: inj_on_subset)
    moreover have "v \<in> set (firsts x)" using v False by (simp add: set_firsts)
    ultimately show ?thesis
      using False idx_map[of h "firsts x" v] by (simp add: relabel_def firsts_rename[OF inj h0])
  qed
  then have "prename (relabel (prename h x) \<circ> h) x = prename (relabel x) x"
    by (intro prename_cong) simp
  then show ?thesis by (simp add: canon_def prename_comp)
qed

section \<open>Values after a step\<close>

lemma step_slot: "step p z s c = Some t \<Longrightarrow> cslot c < length (fst s)"
  by (cases s; cases c) (auto split: if_splits option.splits)

lemma step_vals:
  assumes st: "step p z s c = Some t"
  shows "set (snd t) \<subseteq> insert z (set (snd s) \<union> set_cmd c)"
proof -
  obtain fs ds where s: "s = (fs, ds)" by fastforce
  have u: "set (ds[i := v]) \<subseteq> insert v (set ds)" for i v by (rule set_update_subset_insert)
  show ?thesis
  proof (cases c)
    case (Map f)
    then obtain m where "t = (fs[f := Some m], if wipe p then ds[m := z] else ds)"
      using st by (auto simp: s split: if_splits option.splits)
    then show ?thesis using u[of m z] by (auto simp: s)
  next
    case (Unmap f)
    then obtain m where "t = (fs[f := None], if scrub p then ds[m := z] else ds)"
      using st by (auto simp: s split: if_splits option.splits)
    then show ?thesis using u[of m z] by (auto simp: s)
  next
    case (Write f v)
    then obtain m where "t = (fs, ds[m := v])"
      using st by (auto simp: s split: if_splits option.splits)
    then show ?thesis using u[of m v] \<open>c = Write f v\<close> by (auto simp: s)
  qed
qed

lemma pstep_vals:
  assumes ps: "pstep p u z x c = Some y"
  shows "set (vals y) \<subseteq> insert z (set (vals x) \<union> set_cmd c)"
proof -
  have a: "set (snd (dflt (fst x) (step p z (fst x) c))) \<subseteq> insert z (set (snd (fst x)) \<union> set_cmd c)"
    using step_vals[of p z "fst x" c] by (cases "step p z (fst x) c") (auto simp: dflt_def)
  have b: "set (snd (dflt (snd x) (step p z (snd x) c))) \<subseteq> insert z (set (snd (snd x)) \<union> set_cmd c)"
    using step_vals[of p z "snd x" c] by (cases "step p z (snd x) c") (auto simp: dflt_def)
  have "y = (dflt (fst x) (step p z (fst x) c), dflt (snd x) (step p z (snd x) c))
      \<or> y = (dflt (fst x) (step p z (fst x) c), snd x)"
    using ps by (cases "step p z (fst x) c") (auto simp: pstep_def Let_def dflt_def split: if_splits)
  then show ?thesis using a b by (auto simp: vals_def)
qed

lemma pstep_slot:
  assumes ps: "pstep p u z x c = Some y"
  shows "cslot c < max (length (fst (fst x))) (length (fst (snd x)))"
proof -
  have "step p z (fst x) c \<noteq> None \<or> step p z (snd x) c \<noteq> None"
    using ps by (auto simp: pstep_def Let_def split: if_splits)
  then show ?thesis using step_slot[of p z "fst x" c] step_slot[of p z "snd x" c] by fastforce
qed

lemma set_cmd_single: "a \<in> set_cmd c \<Longrightarrow> b \<in> set_cmd c \<Longrightarrow> a = b"
  by (cases c) auto

section \<open>The checker for pairs\<close>

definition pcmds :: "nat \<Rightarrow> nat \<Rightarrow> nat cmd list" where
  "pcmds n L = concat (map (\<lambda>f. Map f # Unmap f # map (Write f) [0..<Suc L]) [0..<n])"

lemma pcmds_mem: "c \<in> set (pcmds n L) \<longleftrightarrow> cslot c < n \<and> (\<forall>v \<in> set_cmd c. v \<le> L)"
proof (cases c)
  case (Write f v)
  have "Write f v \<in> set (pcmds n L) \<longleftrightarrow> f < n \<and> v < Suc L"
    by (auto simp: pcmds_def image_iff simp del: upt_Suc)
  then show ?thesis using Write by (simp add: less_Suc_eq_le)
qed (auto simp: pcmds_def)

text \<open>For each pair: pod u sees the same in both runs, and for every command (writes with
  every label in use and one new label), the canonical form of the next pair is in the list.\<close>
definition pcheck :: "params \<Rightarrow> nat \<Rightarrow> nat pair list \<Rightarrow> bool" where
  "pcheck p u xs = (let t = RBT.bulkload (map (\<lambda>x. (x, ())) xs);
                        mem = (\<lambda>y. RBT.lookup t y \<noteq> None) in
     mem (init p 0, init p 0) \<and>
     list_all (\<lambda>x. view p u (fst x) = view p u (snd x) \<and>
       list_all (\<lambda>c. case pstep p u 0 x c of None \<Rightarrow> True | Some y \<Rightarrow> mem (canon y))
         (pcmds (max (length (fst (fst x))) (length (fst (snd x)))) (Suc (length (firsts x))))) xs)"

lemma canon_init: "canon (init p 0, init p 0) = (init p 0, init p 0)"
proof -
  have "relabel x 0 = 0" for x by (simp add: relabel_def)
  then show ?thesis by (simp add: canon_def prename_def rename_def init_def map_replicate_const)
qed

lemma length_firsts_canon: "length (firsts (canon x)) = length (firsts x)"
proof -
  have "relabel x 0 = 0" by (simp add: relabel_def)
  then show ?thesis using firsts_rename[OF relabel_inj[of x]] by (simp add: canon_def)
qed

lemma fields_canon: "fst (fst (canon x)) = fst (fst x)" "fst (snd (canon x)) = fst (snd x)"
  by (simp_all add: canon_def prename_def rename_def)

lemma pcheck_closed:
  assumes chk: "pcheck p u xs"
  shows "x \<in> preach p u 0 \<Longrightarrow> canon x \<in> set xs"
proof -
  have mem: "RBT.lookup (RBT.bulkload (map (\<lambda>x. (x, ())) xs)) y \<noteq> None \<longleftrightarrow> y \<in> set xs" for y
    by (auto simp: lookup_bulkload map_of_eq_None_iff image_iff)
  have mem3: "map_of (map (\<lambda>x. (x, ())) xs) y = Some () \<longleftrightarrow> y \<in> set xs" for y
    by (induction xs) auto
  have all: "x \<in> set xs \<Longrightarrow> view p u (fst x) = view p u (snd x) \<and>
      (\<forall>c \<in> set (pcmds (max (length (fst (fst x))) (length (fst (snd x)))) (Suc (length (firsts x)))).
         case pstep p u 0 x c of None \<Rightarrow> True | Some y \<Rightarrow> canon y \<in> set xs)" for x
    using chk by (simp add: pcheck_def Let_def list_all_iff mem mem3 lookup_bulkload cong: option.case_cong)
  show "x \<in> preach p u 0 \<Longrightarrow> canon x \<in> set xs"
  proof (induction rule: preach.induct)
    case preach_init
    then show ?case using chk canon_init[of p]
      by (simp add: pcheck_def Let_def mem mem3 lookup_bulkload)
  next
    case (preach_step x c y)
    let ?A = "insert 0 (set (vals x))"
    let ?L = "Suc (length (firsts x))"
    define g where "g v = (if v \<in> ?A then relabel x v else ?L)" for v
    have g0: "g 0 = 0" by (simp add: g_def relabel_def)
    have agree: "prename g x = canon x"
      unfolding canon_def by (rule prename_cong) (simp add: g_def)
    have g_le: "g v \<le> ?L" for v
      using relabel_le[of v x] by (auto simp: g_def relabel_def)
    have inj: "inj_on g (insert 0 (set (vals x) \<union> set_cmd c))"
    proof (rule inj_onI)
      fix v w assume v: "v \<in> insert 0 (set (vals x) \<union> set_cmd c)"
        and w: "w \<in> insert 0 (set (vals x) \<union> set_cmd c)" and eq: "g v = g w"
      show "v = w"
      proof (cases "v \<in> ?A"; cases "w \<in> ?A")
        assume "v \<in> ?A" "w \<in> ?A"
        then have "relabel x v = relabel x w" using eq by (simp add: g_def)
        then show ?thesis using inj_onD[OF relabel_inj[of x]] \<open>v \<in> ?A\<close> \<open>w \<in> ?A\<close> by blast
      next
        assume a: "v \<in> ?A" "w \<notin> ?A"
        then have "g v \<le> length (firsts x)" using relabel_le[of v x] by (auto simp: g_def relabel_def)
        then show ?thesis using eq a by (simp add: g_def)
      next
        assume a: "v \<notin> ?A" "w \<in> ?A"
        then have "g w \<le> length (firsts x)" using relabel_le[of w x] by (auto simp: g_def relabel_def)
        then show ?thesis using eq a by (simp add: g_def)
      next
        assume "v \<notin> ?A" "w \<notin> ?A"
        then show ?thesis using v w set_cmd_single by auto
      qed
    qed
    have st: "pstep p u 0 (canon x) (map_cmd g c) = Some (prename g y)"
      using pedge[of p u g 0 x c] preach_step.hyps(2) by (simp add: g0 agree)
    have "map_cmd g c \<in> set (pcmds (max (length (fst (fst (canon x)))) (length (fst (snd (canon x)))))
                                    (Suc (length (firsts (canon x)))))"
      using pstep_slot[OF st] g_le by (auto simp: pcmds_mem cmd.set_map length_firsts_canon)
    then have "case pstep p u 0 (canon x) (map_cmd g c) of None \<Rightarrow> True | Some y \<Rightarrow> canon y \<in> set xs"
      using all[OF preach_step.IH] by blast
    then have "canon (prename g y) \<in> set xs" using st by simp
    moreover have "canon (prename g y) = canon y"
    proof (rule canon_rename)
      show "inj_on g (insert 0 (set (vals y)))"
        by (rule inj_on_subset[OF inj]) (use pstep_vals[OF preach_step.hyps(2)] in auto)
      show "g 0 = 0" by (rule g0)
    qed
    ultimately show ?case by simp
  qed
qed

section \<open>What pod u sees does not depend on the names of values\<close>

lemma view_rename: "view p u (rename h s) = map (map_option h) (view p u s)"
  by (simp add: view_def rename_def split: option.split)

lemma view_vals: "Some v \<in> set (view p u s) \<Longrightarrow> v \<in> set (snd s)"
  by (auto simp: view_def split: option.splits if_splits)

theorem pair_certificate_sound:
  assumes chk: "pcheck p u xs" and x: "x \<in> preach p u (0::nat)"
  shows "view p u (fst x) = view p u (snd x)"
proof -
  have "canon x \<in> set xs" using pcheck_closed[OF chk x] .
  then have eq: "view p u (fst (canon x)) = view p u (snd (canon x))"
    using chk by (auto simp: pcheck_def Let_def list_all_iff)
  let ?h = "relabel x"
  have inj: "inj_on (map_option ?h) (set (view p u (fst x)) \<union> set (view p u (snd x)))"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> set (view p u (fst x)) \<union> set (view p u (snd x))"
      and b: "b \<in> set (view p u (fst x)) \<union> set (view p u (snd x))"
      and e: "map_option ?h a = map_option ?h b"
    show "a = b"
    proof (cases a; cases b)
      fix v w assume av: "a = Some v" and bw: "b = Some w"
      have "v \<in> set (vals x)" "w \<in> set (vals x)"
        using a b av bw by (auto simp: vals_def dest: view_vals)
      moreover have "relabel x v = relabel x w" using e av bw by simp
      ultimately show ?thesis using inj_onD[OF relabel_inj[of x]] av bw by blast
    qed (use e in auto)
  qed
  have "map (map_option ?h) (view p u (fst x)) = map (map_option ?h) (view p u (snd x))"
    using eq by (simp add: canon_def prename_def view_rename)
  then show ?thesis using inj_on_map_eq_map[OF inj] by simp
qed

section \<open>Reading the packed pairs of the GPU (not trusted)\<close>

definition decode_vals :: "params \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat state" where
  "decode_vals p vb n = (let nf = pods p * slots p in
     (map (\<lambda>i. let v = n div 2 ^ (3 * i) mod 8 in if v = 0 then None else Some (v - 1)) [0..<nf],
      map (\<lambda>m. n div 2 ^ (3 * nf + vb * m) mod 2 ^ vb) [0..<pages p]))"

definition pcheck_packed :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> integer \<Rightarrow>
    integer \<Rightarrow> integer list \<Rightarrow> bool" where
  "pcheck_packed np ns npg w sc ca vb u xs =
     (let p = \<lparr>pods = nat_of_integer np, slots = nat_of_integer ns, pages = nat_of_integer npg,
               wipe = w, scrub = sc, check_all = ca\<rparr>;
          b = nat_of_integer vb
      in pcheck p (nat_of_integer u)
           (map (\<lambda>k. let n = nat_of_integer k in (decode_vals p b (n mod 2 ^ 32), decode_vals p b (n div 2 ^ 32))) xs))"

export_code check_packed pcheck_packed in SML module_name PageClasses file_prefix page_classes

end
