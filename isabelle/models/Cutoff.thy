(* Cutoff: a model with any number of parts is reduced to the model the checker ran, by keeping
   the parts a property talks about and dropping the others. A step of a kept part is a step of
   the small model; a step of a dropped part leaves the kept parts as they are. *)

theory Cutoff
  imports Sweep
begin

definition keep :: "('c \<Rightarrow> 'd option) \<Rightarrow> 'c list \<Rightarrow> 'd list" where
  "keep m cs = List.map_filter m cs"

lemma keep_Nil [simp]: "keep m [] = []"
  by (simp add: keep_def map_filter_def)

lemma keep_snoc [simp]:
  "keep m (cs @ [c]) = keep m cs @ (case m c of None \<Rightarrow> [] | Some d \<Rightarrow> [d])"
  by (cases "m c") (auto simp: keep_def map_filter_def)

locale cutoff =
  fixes initB :: 's and stepB :: "'s \<Rightarrow> 'c \<Rightarrow> 's option"
    and initS :: 't and stepS :: "'t \<Rightarrow> 'd \<Rightarrow> 't option"
    and p :: "'s \<Rightarrow> 't" and m :: "'c \<Rightarrow> 'd option"
  assumes p_init: "p initB = initS"
    and kept: "m c = Some d \<Longrightarrow> stepS (p s) d = map_option p (stepB s c)"
    and dropped: "m c = None \<Longrightarrow> stepB s c = Some t \<Longrightarrow> p t = p s"
begin

theorem run_proj: "p (run initB stepB cs) = run initS stepS (keep m cs)"
proof (induction cs rule: rev_induct)
  case Nil then show ?case by (simp add: p_init)
next
  case (snoc c cs)
  let ?s = "run initB stepB cs"
  show ?case
  proof (cases "m c")
    case None
    then show ?thesis using snoc dropped[of c ?s]
      by (cases "stepB ?s c") (simp_all add: dflt_def)
  next
    case (Some d)
    then show ?thesis using snoc kept[of c d ?s]
      by (cases "stepB ?s c") (simp_all add: dflt_def)
  qed
qed

text \<open>Invariants: what holds in every run of the small model holds of the kept parts.\<close>
corollary inv_cut:
  "(\<And>ds. good (run initS stepS ds)) \<Longrightarrow> good (p (run initB stepB cs))"
  by (simp add: run_proj)

lemma keep_purge:
  "(\<And>c d. m c = Some d \<Longrightarrow> flowsB (actorB c) u \<longleftrightarrow> flowsS (actorS d) u') \<Longrightarrow>
   keep m (purge flowsB actorB u cs) = purge flowsS actorS u' (keep m cs)"
  by (induction cs rule: rev_induct) (auto simp: purge_def split: option.splits)

text \<open>Separation: if the observer's view comes from the kept parts, and a kept command is purged
  in the big model exactly when it is purged in the small one, separation of the small model for
  every list of commands gives separation of the big model.\<close>
theorem sep_cut:
  assumes small: "\<And>ds. viewS u' (run initS stepS ds) = viewS u' (run initS stepS (purge flowsS actorS u' ds))"
    and view: "\<And>s. viewB u s = viewS u' (p s)"
    and act: "\<And>c d. m c = Some d \<Longrightarrow> flowsB (actorB c) u \<longleftrightarrow> flowsS (actorS d) u'"
  shows "viewB u (run initB stepB cs) = viewB u (run initB stepB (purge flowsB actorB u cs))"
proof -
  have "keep m (purge flowsB actorB u cs) = purge flowsS actorS u' (keep m cs)"
    by (rule keep_purge) (rule act)
  then show ?thesis using small[of "keep m cs"] by (simp add: view run_proj)
qed

end

end
