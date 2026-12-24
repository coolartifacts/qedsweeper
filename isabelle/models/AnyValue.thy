(* Values of any size, for models that only copy their values and compare them with constants.

   Many models carry data (page contents, timer values, messages) that the steps only move around,
   compare with a few constants K (such as 0, "empty") and show to observers. For such a model the
   checker is run with three kinds of values only: the constants, a value A and a value B. The
   theorems below show that this proves the property for values of any size.

   The idea: follow one value a at a time. The function h a keeps the constants, sends a to A and
   every other value to B. It is not injective, but a step that only copies and compares with
   constants commutes with it (the edge theorem of the model, one case per command). So the image
   of every reachable state, or pair of runs, is reachable in the model with three values, and the
   checker has looked at it.
   - Invariants: if the property does not look at the values beyond what h a keeps, it holds.
   - Separation: if an observer saw different values x and y in two runs, then h x keeps them
     apart (x goes to A, y does not), so the checker would have seen a difference already.

   The edge theorem of a model usually needs some facts about the state, such as the lengths of
   its lists and that its indices are in range. These facts (wfs) do not depend on the values. They
   are not proven by hand: the checker tests them in every state of the list, and since a state and
   its image under h a agree on them, they hold in every reachable state of the real model. *)

theory AnyValue
  imports Sweep
begin

definition cls :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cls K A B a x = (if x \<in> K then x else if x = a then A else B)"

locale labels =
  fixes K :: "nat set" and A B :: nat
  assumes AO: "A \<noteq> B" "A \<notin> K" "B \<notin> K"
begin

abbreviation h :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "h a \<equiv> cls K A B a"

lemma h_const [simp]: "k \<in> K \<Longrightarrow> h a k = k"
  by (simp add: cls_def)

lemma h_eq_const [simp]: "k \<in> K \<Longrightarrow> h a x = k \<longleftrightarrow> x = k"
  using AO by (auto simp: cls_def)

lemma h_sep: "(\<forall>a. h a x = h a y) \<Longrightarrow> x = y"
proof -
  assume all: "\<forall>a. h a x = h a y"
  then have e: "h x x = h x y" by blast
  show "x = y"
  proof (cases "x \<in> K")
    case True
    then have "h x y = x" using e by simp
    then show ?thesis using True by simp
  next
    case False
    then have "h x x = A" by (simp add: cls_def)
    then show ?thesis using e AO by (auto simp: cls_def split: if_splits)
  qed
qed

end

lemma pred_option_code [code]: "pred_option P x = (case x of None \<Rightarrow> True | Some y \<Rightarrow> P y)"
  by (cases x) auto

text \<open>Telling values apart through every h a, for options and lists of them.\<close>
lemma map_opt_cong:
  "(\<And>x f. x \<in> set xs \<Longrightarrow> f \<in> set_option x \<Longrightarrow> F' f = G (F f)) \<Longrightarrow>
   map (map_option F') xs = map (map_option G) (map (map_option F) xs)"
  by (induction xs) (auto simp: option.map_comp intro!: option.map_cong0)

lemma sep_opt: "(\<forall>a. map_option (f a) p = map_option (f a) q) \<Longrightarrow> (\<And>x y. (\<forall>a. f a x = f a y) \<Longrightarrow> x = y) \<Longrightarrow> p = q"
  by (cases p; cases q) auto

lemma sep_list:
  assumes all: "\<forall>a. map (f a) xs = map (f a) ys" and base: "\<And>x y. (\<forall>a. f a x = f a y) \<Longrightarrow> x = y"
  shows "xs = ys"
proof (rule nth_equalityI)
  show l: "length xs = length ys" using all by (metis length_map)
  fix i assume "i < length xs"
  then have "\<forall>a. f a (xs ! i) = f a (ys ! i)" using all l by (metis nth_map)
  then show "xs ! i = ys ! i" by (rule base)
qed

section \<open>Invariants\<close>

theorem inv_any:
  assumes n: "0 < n"
    and chk: "\<forall>i < n. inv_check init cmds' step dec enc (\<lambda>s. good s \<and> wfs s) n i ks"
    and init: "rs init = init"
    and edge: "\<And>s c. wfs s \<Longrightarrow> real c \<Longrightarrow> step (rs s) (rc c) = map_option rs (step s c)"
    and cover: "\<And>c. real c \<Longrightarrow> rc c \<in> set cmds'"
    and wfs: "\<And>s. wfs (rs s) \<Longrightarrow> wfs s"
    and good: "\<And>s. good (rs s) \<Longrightarrow> good s"
    and cs: "\<forall>c \<in> set cs. real c"
    and s: "s \<in> reach init cs step"
  shows "good s"
proof -
  have all: "good s' \<and> wfs s'" if "s' \<in> reach init cmds' step" for s'
    using inv_check_sound[OF n chk that] .
  have "rs s \<in> reach init cmds' step" using s
  proof (induction rule: reach.induct)
    case start then show ?case using init by (simp add: reach.start)
  next
    case (succ s c t)
    have "wfs s" using all[OF succ.IH] wfs by blast
    then have "step (rs s) (rc c) = Some (rs t)" using edge cs succ.hyps by simp
    then show ?case using reach.succ[OF succ.IH cover] cs succ.hyps by blast
  qed
  then show ?thesis using all good by blast
qed

section \<open>Separation\<close>

text \<open>The pair checker that also tests wfs in both runs.\<close>
definition sepw_check :: "'s \<Rightarrow> 'c list \<Rightarrow> ('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow> ('c \<Rightarrow> 'd) \<Rightarrow>
    ('d \<Rightarrow> 's \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('k::linorder \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'k) \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('k \<times> 'k) list \<Rightarrow> bool" where
  "sepw_check init cmds step flows actor view wfs dec enc u =
     check_part (init, init) (pcmds flows actor u cmds) (pstep step) (map_prod dec dec) (map_prod enc enc)
       (\<lambda>x. same_view view u x \<and> wfs (fst x) \<and> wfs (snd x))"

text \<open>An accepted list still proves separation for the commands of the list.\<close>
theorem sepw_check_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sepw_check init cmds step flows actor view wfs dec enc u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init step cs) = view u (run init step (purge flows actor u cs))"
proof -
  assume n: "0 < n" and chk: "\<forall>i < n. sepw_check init cmds step flows actor view wfs dec enc u n i ks"
    and cs: "set cs \<subseteq> set cmds"
  have chk': "\<forall>i < n. check_part (init, init) (pcmds flows actor u cmds) (pstep step) (map_prod dec dec) (map_prod enc enc)
       (\<lambda>x. same_view view u x \<and> wfs (fst x) \<and> wfs (snd x)) n i ks"
    using chk by (simp add: sepw_check_def)
  have "same_view view u (run init step cs, run init step (purge flows actor u cs))"
    using check_sound[OF n chk' pair_reach[OF cs]] by simp
  then show ?thesis by (simp add: same_view_def)
qed

lemma pstep_edge:
  assumes "step (f s) c' = map_option f (step s c)" "step (f t) c' = map_option f (step t c)"
  shows "pstep step (f s, f t) (b, c') = map_option (map_prod f f) (pstep step (s, t) (b, c))"
  using assms by (cases "step s c"; cases "step t c") (auto simp: pstep_def dflt_def)

theorem sep_any:
  assumes n: "0 < n"
    and chk: "\<forall>i < n. sepw_check init cmds' step flows actor view wfs dec enc u n i ks"
    and init: "\<And>a. rs a init = init"
    and edge: "\<And>a s c. wfs s \<Longrightarrow> real c \<Longrightarrow> step (rs a s) (rc a c) = map_option (rs a) (step s c)"
    and cover: "\<And>a c. real c \<Longrightarrow> rc a c \<in> set cmds'"
    and actor: "\<And>a c. actor (rc a c) = actor c"
    and wfs: "\<And>a s. wfs (rs a s) \<Longrightarrow> wfs s"
    and view: "\<And>s t. wfs s \<Longrightarrow> wfs t \<Longrightarrow> (\<forall>a. view u (rs a s) = view u (rs a t)) \<Longrightarrow> view u s = view u t"
    and cs: "\<forall>c \<in> set cs. real c"
  shows "view u (run init step cs) = view u (run init step (purge flows actor u cs))"
proof -
  let ?S = "reach (init, init) (pcmds flows actor u cmds') (pstep step)"
  let ?good = "\<lambda>x. same_view view u x \<and> wfs (fst x) \<and> wfs (snd x)"
  have all: "?good x" if "x \<in> ?S" for x
    using check_sound[OF n _ that] chk unfolding sepw_check_def by blast
  have img: "map_prod (rs a) (rs a) x \<in> ?S" if x: "x \<in> reach (init, init) (pcmds flows actor u cs) (pstep step)" for a x
    using x
  proof (induction rule: reach.induct)
    case start then show ?case using init by (simp add: reach.start)
  next
    case (succ x bc y)
    obtain s t where x: "x = (s, t)" by (cases x)
    obtain c where bc: "bc = (flows (actor c) u, c)" and c: "c \<in> set cs"
      using succ.hyps(2) by (auto simp: pcmds_def)
    have w: "wfs s" "wfs t" using all[OF succ.IH] wfs by (auto simp: x)
    have r: "real c" using cs c by blast
    have "pstep step (rs a s, rs a t) (flows (actor c) u, rc a c) = map_option (map_prod (rs a) (rs a)) (pstep step (s, t) bc)"
      unfolding bc by (rule pstep_edge) (use edge w r in auto)
    moreover have "(flows (actor c) u, rc a c) \<in> set (pcmds flows actor u cmds')"
      unfolding pcmds_def set_map by (rule image_eqI[where x = "rc a c"]) (simp_all add: actor cover r)
    ultimately show ?case using reach.succ[OF succ.IH] succ.hyps(3) by (auto simp: x)
  qed
  let ?x = "(run init step cs, run init step (purge flows actor u cs))"
  have x: "?x \<in> reach (init, init) (pcmds flows actor u cs) (pstep step)"
    by (rule pair_reach) simp
  have g: "?good (map_prod (rs a) (rs a) ?x)" for a using all[OF img[OF x]] .
  then have "wfs (run init step cs)" "wfs (run init step (purge flows actor u cs))" using wfs by auto
  moreover have "\<forall>a. view u (rs a (run init step cs)) = view u (rs a (run init step (purge flows actor u cs)))"
    using g by (simp add: same_view_def)
  ultimately show ?thesis by (rule view)
qed

end
