(* When a smaller model stands for the real one.

   The checker (Sweep.thy) proves a property for every reachable state of the model it is given.
   That model is often reduced: values grouped into classes, generations renamed, variables that are
   no longer read reset, interchangeable parts put in a standard order. This theory states once what
   such a reduction must satisfy, as a relation R between states of the real model and states of the
   reduced one ("they carry the same information"):

     start    the start states are related;
     step     every step of the real model from a related state is matched by a step of the reduced
              model to a related state;
     respect  a related state of the reduced model that is good implies that the real one is good.

   Then every reachable real state is related to a reachable reduced state (reduce_reach), and a
   property accepted for the reduced model holds in the real one (reduce_good, reduce_inv_check).
   Nothing here depends on how R was found: classes, patterns, symmetry and renamings are all
   instances. The real model may also keep an invariant in R, for example that a new label is fresh. *)

theory Reduce
  imports Sweep
begin

theorem reduce_reach:
  assumes start: "R init init'"
    and sim: "\<And>s s' c t. R s s' \<Longrightarrow> c \<in> set cmds \<Longrightarrow> step s c = Some t \<Longrightarrow>
                \<exists>c' \<in> set cmds'. \<exists>t'. step' s' c' = Some t' \<and> R t t'"
    and s: "s \<in> reach init cmds step"
  shows "\<exists>s' \<in> reach init' cmds' step'. R s s'"
  using s
proof (induction rule: reach.induct)
  case start then show ?case using assms(1) by (blast intro: reach.start)
next
  case (succ s c t)
  then obtain s' where s': "s' \<in> reach init' cmds' step'" "R s s'" by blast
  then obtain c' t' where "c' \<in> set cmds'" "step' s' c' = Some t'" "R t t'" using sim succ.hyps by blast
  then show ?case using s' by (blast intro: reach.succ)
qed

theorem reduce_good:
  assumes "R init init'"
    and "\<And>s s' c t. R s s' \<Longrightarrow> c \<in> set cmds \<Longrightarrow> step s c = Some t \<Longrightarrow>
                \<exists>c' \<in> set cmds'. \<exists>t'. step' s' c' = Some t' \<and> R t t'"
    and respect: "\<And>s s'. R s s' \<Longrightarrow> good' s' \<Longrightarrow> good s"
    and all: "\<And>s'. s' \<in> reach init' cmds' step' \<Longrightarrow> good' s'"
    and "s \<in> reach init cmds step"
  shows "good s"
proof -
  obtain s' where "s' \<in> reach init' cmds' step'" "R s s'"
    using reduce_reach[of R init init' cmds step cmds' step' s] assms(1,2,5) by blast
  then show ?thesis using respect all by blast
qed

text \<open>With the checker: an accepted list for the reduced model proves the property of the real one.\<close>
theorem reduce_inv_check:
  assumes "R init init'"
    and "\<And>s s' c t. R s s' \<Longrightarrow> c \<in> set cmds \<Longrightarrow> step s c = Some t \<Longrightarrow>
                \<exists>c' \<in> set cmds'. \<exists>t'. step' s' c' = Some t' \<and> R t t'"
    and "\<And>s s'. R s s' \<Longrightarrow> good' s' \<Longrightarrow> good s"
    and "0 < n" "\<forall>i < n. inv_check init' cmds' step' dec enc good' n i ks"
    and "s \<in> reach init cmds step"
  shows "good s"
proof (rule reduce_good[where R = R and init' = init' and cmds' = cmds' and step' = step' and good' = good'])
  show "\<And>s'. s' \<in> reach init' cmds' step' \<Longrightarrow> good' s'"
    using inv_check_sound[OF assms(4,5)] by blast
qed (use assms in auto)

section \<open>The common case: a renaming that commutes with the step\<close>

text \<open>If renaming states with h and commands with hc commutes with the step, the renamed model
  stands for the real one. This is the edge theorem of the memory model, for any h; for a reduction by
  information, h only has to keep what the steps and the property look at.\<close>
corollary rename_reach:
  assumes "h init = init'"
    and "\<And>c. c \<in> set cmds \<Longrightarrow> hc c \<in> set cmds'"
    and "\<And>s c. s \<in> reach init cmds step \<Longrightarrow> c \<in> set cmds \<Longrightarrow> step s c \<noteq> None \<Longrightarrow>
                 step' (h s) (hc c) = map_option h (step s c)"
    and "s \<in> reach init cmds step"
  shows "h s \<in> reach init' cmds' step'"
proof -
  let ?R = "\<lambda>s s'. s \<in> reach init cmds step \<and> s' = h s"
  have "\<exists>s' \<in> reach init' cmds' step'. ?R s s'"
  proof (rule reduce_reach[where R = ?R])
    show "?R init init'" using assms(1) by (simp add: reach.start)
  next
    fix s s' c t assume r: "?R s s'" and c: "c \<in> set cmds" and st: "step s c = Some t"
    then have "step' s' (hc c) = Some (h t)" using assms(3)[of s c] by simp
    then show "\<exists>c' \<in> set cmds'. \<exists>t'. step' s' c' = Some t' \<and> ?R t t'"
      using assms(2)[OF c] r c st by (blast intro: reach.succ)
  qed (rule assms(4))
  then show ?thesis by blast
qed

end
