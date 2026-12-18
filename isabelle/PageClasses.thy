(* The page model with arbitrary values, its class graph, and a proven checker.

   1. The model is written once, for any type of values 'v.
   2. One theorem per command: renaming the values (any function h) commutes with the step.
      With h = class_of, every concrete step (any natural number) is matched by a step of
      the class graph (Zero / Nonzero). These are the edge theorems.
   3. A checker, proven sound: if it accepts a list of class states, the properties hold in
      every reachable concrete state, for every value a page can hold.
   The search (GPU) is not trusted: the checker recomputes every edge with the proven step. *)

theory PageClasses
  imports Main "HOL-Library.RBT" "HOL-Library.List_Lexorder" "HOL-Library.Option_ord"
    "HOL-Library.Product_Lexorder" "HOL-Library.Code_Target_Numeral"
begin

section \<open>The model, for any type of values\<close>

record params =
  pods :: nat
  slots :: nat
  pages :: nat
  wipe :: bool       \<comment> \<open>clear a page when it is mapped\<close>
  scrub :: bool      \<comment> \<open>clear a page when it is unmapped\<close>
  check_all :: bool  \<comment> \<open>the allocator looks at all pods (correct) or only the requesting pod (bug)\<close>

text \<open>A state: for each slot, the physical page it maps (if any); for each page, its content.\<close>
type_synonym 'v state = "nat option list \<times> 'v list"

datatype 'v cmd = Map nat | Unmap nat | Write nat 'v

definition used :: "params \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "used p fs f m \<longleftrightarrow>
     list_ex (\<lambda>g. (check_all p \<or> g div slots p = f div slots p) \<and> fs ! g = Some m) [0..<length fs]"

definition free_page :: "params \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat option" where
  "free_page p fs f = find (\<lambda>m. \<not> used p fs f m) [0..<pages p]"

text \<open>z is the value of a cleared page.\<close>
fun step :: "params \<Rightarrow> 'v \<Rightarrow> 'v state \<Rightarrow> 'v cmd \<Rightarrow> 'v state option" where
  "step p z (fs, ds) (Map f) =
     (if length fs \<le> f then None else
      case fs ! f of Some _ \<Rightarrow> None | None \<Rightarrow>
      (case free_page p fs f of None \<Rightarrow> None
       | Some m \<Rightarrow> Some (fs[f := Some m], if wipe p then ds[m := z] else ds)))"
| "step p z (fs, ds) (Unmap f) =
     (if length fs \<le> f then None else
      case fs ! f of None \<Rightarrow> None
      | Some m \<Rightarrow> Some (fs[f := None], if scrub p then ds[m := z] else ds))"
| "step p z (fs, ds) (Write f v) =
     (if length fs \<le> f then None else
      case fs ! f of None \<Rightarrow> None
      | Some m \<Rightarrow> Some (fs, ds[m := v]))"

definition init :: "params \<Rightarrow> 'v \<Rightarrow> 'v state" where
  "init p z = (replicate (pods p * slots p) None, replicate (pages p) z)"

inductive_set reach :: "params \<Rightarrow> 'v \<Rightarrow> 'v state set" for p z where
  reach_init: "init p z \<in> reach p z"
| reach_step: "s \<in> reach p z \<Longrightarrow> step p z s c = Some t \<Longrightarrow> t \<in> reach p z"

section \<open>The properties\<close>

definition no_double :: "'v state \<Rightarrow> bool" where
  "no_double s \<longleftrightarrow> (let fs = fst s in
     list_all (\<lambda>g. list_all (\<lambda>h. g = h \<or> fs ! g = None \<or> fs ! g \<noteq> fs ! h) [0..<length fs]) [0..<length fs])"

text \<open>Every page that no slot maps is known to be clear (is_clear says what "known clear" is).\<close>
definition free_clear :: "('v \<Rightarrow> bool) \<Rightarrow> 'v state \<Rightarrow> bool" where
  "free_clear is_clear s \<longleftrightarrow>
     list_all (\<lambda>m. Some m \<in> set (fst s) \<or> is_clear (snd s ! m)) [0..<length (snd s)]"

section \<open>Edge theorems: one per command\<close>

definition rename :: "('v \<Rightarrow> 'w) \<Rightarrow> 'v state \<Rightarrow> 'w state" where
  "rename h s = (fst s, map h (snd s))"

theorem edge_map:
  "step p (h z) (rename h s) (map_cmd h (Map f)) = map_option (rename h) (step p z s (Map f))"
  by (cases s) (auto simp: rename_def map_update split: option.split)

theorem edge_unmap:
  "step p (h z) (rename h s) (map_cmd h (Unmap f)) = map_option (rename h) (step p z s (Unmap f))"
  by (cases s) (auto simp: rename_def map_update split: option.split)

theorem edge_write:
  "step p (h z) (rename h s) (map_cmd h (Write f v)) = map_option (rename h) (step p z s (Write f v))"
  by (cases s) (auto simp: rename_def map_update split: option.split)

theorem edge: "step p (h z) (rename h s) (map_cmd h c) = map_option (rename h) (step p z s c)"
  by (cases c) (simp_all only: edge_map edge_unmap edge_write)

theorem reach_rename: "s \<in> reach p z \<Longrightarrow> rename h s \<in> reach p (h z)"
proof (induction rule: reach.induct)
  case reach_init
  show ?case using reach.reach_init[of p "h z"] by (simp add: init_def rename_def)
next
  case (reach_step s c t)
  have "step p (h z) (rename h s) (map_cmd h c) = Some (rename h t)"
    using reach_step.hyps(2) by (simp add: edge)
  from reach_step.IH this show ?case by (rule reach.reach_step)
qed

lemma no_double_rename [simp]: "no_double (rename h s) = no_double s"
  by (simp add: no_double_def rename_def)

lemma free_clear_rename:
  assumes "\<And>v. is_clear' (h v) \<Longrightarrow> is_clear v"
  shows "free_clear is_clear' (rename h s) \<Longrightarrow> free_clear is_clear s"
  using assms by (auto simp: free_clear_def rename_def list_all_iff)

section \<open>The classes\<close>

datatype cls = Zero | Nonzero

definition class_of :: "nat \<Rightarrow> cls" where
  "class_of v = (if v = 0 then Zero else Nonzero)"

instantiation cls :: linorder
begin
definition less_eq_cls :: "cls \<Rightarrow> cls \<Rightarrow> bool" where "less_eq_cls a b \<longleftrightarrow> a = Zero \<or> b = Nonzero"
definition less_cls :: "cls \<Rightarrow> cls \<Rightarrow> bool" where "less_cls a b \<longleftrightarrow> a = Zero \<and> b = Nonzero"
instance proof
  fix a b c :: cls
  show "a < b \<longleftrightarrow> a \<le> b \<and> \<not> b \<le> a" by (cases a; cases b) (simp_all add: less_eq_cls_def less_cls_def)
  show "a \<le> a" by (cases a) (simp_all add: less_eq_cls_def)
  show "a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> a \<le> c" by (cases a; cases b; cases c) (simp_all add: less_eq_cls_def)
  show "a \<le> b \<Longrightarrow> b \<le> a \<Longrightarrow> a = b" by (cases a; cases b) (simp_all add: less_eq_cls_def)
  show "a \<le> b \<or> b \<le> a" by (cases a; cases b) (simp_all add: less_eq_cls_def)
qed
end

theorem classes_cover:
  "s \<in> reach p 0 \<Longrightarrow> rename class_of s \<in> reach p Zero"
  using reach_rename[of s p 0 class_of] by (simp add: class_of_def)

section \<open>The checker\<close>

definition all_cmds :: "nat \<Rightarrow> cls cmd list" where
  "all_cmds n = concat (map (\<lambda>f. [Map f, Unmap f, Write f Zero, Write f Nonzero]) [0..<n])"

lemma all_cmds_complete:
  assumes "step p z s c = Some t" "length (fst s) = n"
  shows "c \<in> set (all_cmds n)"
proof (cases c)
  case (Map f)
  then show ?thesis using assms by (cases s) (auto simp: all_cmds_def split: if_splits option.splits)
next
  case (Unmap f)
  then show ?thesis using assms by (cases s) (auto simp: all_cmds_def split: if_splits option.splits)
next
  case (Write f v)
  then show ?thesis using assms by (cases s; cases v) (auto simp: all_cmds_def split: if_splits option.splits)
qed

definition good :: "params \<Rightarrow> cls state \<Rightarrow> bool" where
  "good p s \<longleftrightarrow> length (fst s) = pods p * slots p \<and> no_double s \<and> free_clear (\<lambda>c. c = Zero) s"

definition check :: "params \<Rightarrow> cls state list \<Rightarrow> bool" where
  "check p xs = (let t = RBT.bulkload (map (\<lambda>x. (x, ())) xs);
                     mem = (\<lambda>y. RBT.lookup t y \<noteq> None) in
     mem (init p Zero) \<and>
     list_all (\<lambda>x. good p x \<and>
       list_all (\<lambda>c. case step p Zero x c of None \<Rightarrow> True | Some y \<Rightarrow> mem y) (all_cmds (pods p * slots p))) xs)"

lemma check_closed:
  assumes "check p xs"
  shows "s \<in> reach p Zero \<Longrightarrow> s \<in> set xs"
proof -
  have mem: "RBT.lookup (RBT.bulkload (map (\<lambda>x. (x, ())) xs)) y \<noteq> None \<longleftrightarrow> y \<in> set xs" for y
    by (auto simp: lookup_bulkload map_of_eq_None_iff image_iff)
  have mem2: "RBT.lookup (RBT.bulkload (map (\<lambda>x. (x, ())) xs)) y = Some () \<longleftrightarrow> y \<in> set xs" for y
    using mem[of y] by (cases "RBT.lookup (RBT.bulkload (map (\<lambda>x. (x, ())) xs)) y") auto
  have mem3: "map_of (map (\<lambda>x. (x, ())) xs) y = Some () \<longleftrightarrow> y \<in> set xs" for y
    by (induction xs) auto
  have all: "x \<in> set xs \<Longrightarrow> good p x \<and> (\<forall>c \<in> set (all_cmds (pods p * slots p)).
               case step p Zero x c of None \<Rightarrow> True | Some y \<Rightarrow> y \<in> set xs)" for x
    using assms by (simp add: check_def Let_def list_all_iff mem mem2 mem3 cong: option.case_cong)
  show "s \<in> reach p Zero \<Longrightarrow> s \<in> set xs"
  proof (induction rule: reach.induct)
    case reach_init
    then show ?case using assms by (simp add: check_def Let_def mem mem2 mem3)
  next
    case (reach_step s c t)
    have "good p s" using all reach_step.IH by blast
    then have "c \<in> set (all_cmds (pods p * slots p))"
      using all_cmds_complete reach_step.hyps(2) by (auto simp: good_def)
    then show ?case using all[OF reach_step.IH] reach_step.hyps(2) by fastforce
  qed
qed

text \<open>The main theorem: what the accepted certificate says about the real model.\<close>
theorem certificate_sound:
  assumes "check p xs" and "s \<in> reach p (0::nat)"
  shows "no_double s \<and> free_clear (\<lambda>v. v = 0) s"
proof -
  have "rename class_of s \<in> set xs" using check_closed[OF assms(1) classes_cover[OF assms(2)]] .
  then have "good p (rename class_of s)" using assms(1) by (auto simp: check_def Let_def list_all_iff)
  then have g: "no_double s" "free_clear (\<lambda>c. c = Zero) (rename class_of s)" by (simp_all add: good_def)
  have "free_clear (\<lambda>v. v = 0) s"
    by (rule free_clear_rename[where h = class_of and is_clear' = "\<lambda>c. c = Zero"])
       (use g in \<open>auto simp: class_of_def split: if_splits\<close>)
  with g show ?thesis by simp
qed

section \<open>Reading the packed states of the GPU (not trusted: a wrong reading cannot make check
  accept a wrong certificate, because the theorem above holds for any list)\<close>

definition decode :: "params \<Rightarrow> nat \<Rightarrow> cls state" where
  "decode p n = (let nf = pods p * slots p in
     (map (\<lambda>i. let v = n div 2 ^ (3 * i) mod 8 in if v = 0 then None else Some (v - 1)) [0..<nf],
      map (\<lambda>m. if n div 2 ^ (3 * nf + m) mod 2 = 0 then Zero else Nonzero) [0..<pages p]))"

definition check_packed :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> integer list \<Rightarrow> bool" where
  "check_packed np ns npg w sc ca xs =
     (let p = \<lparr>pods = nat_of_integer np, slots = nat_of_integer ns, pages = nat_of_integer npg,
               wipe = w, scrub = sc, check_all = ca\<rparr>
      in check p (map (decode p \<circ> nat_of_integer) xs))"

end
