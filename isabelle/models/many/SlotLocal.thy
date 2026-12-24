(* Any number of slots from one slot. A model with any number of slots is related to a small
   model of one slot and its environment by a map alpha k: the state as slot k sees it. If each
   step of the big model, seen from slot k, either changes nothing or is a step of the small
   model, whenever every slot is in a state the small model reaches, then every slot of every
   reachable big state is in a state the small model reaches. What the checker proved for those
   states then holds for every slot, whatever their number. *)

theory SlotLocal
  imports Models.Sweep
begin

theorem slot_local:
  assumes init: "\<And>k. \<alpha> k b0 = initL"
    and sim: "\<And>b c k. (\<forall>j. \<alpha> j b \<in> reach initL LC stepL) \<Longrightarrow> P c \<Longrightarrow>
       \<alpha> k (nxt b c) = \<alpha> k b \<or> (\<exists>lc \<in> set LC. stepL (\<alpha> k b) lc = Some (\<alpha> k (nxt b c)))"
    and cs: "\<forall>c \<in> set cs. P c"
  shows "\<alpha> k (foldl nxt b0 cs) \<in> reach initL LC stepL"
proof -
  have "\<forall>k. \<alpha> k (foldl nxt b0 cs) \<in> reach initL LC stepL" using cs
  proof (induction cs rule: rev_induct)
    case Nil show ?case by (simp add: init reach.start)
  next
    case (snoc c cs)
    then have IH: "\<forall>j. \<alpha> j (foldl nxt b0 cs) \<in> reach initL LC stepL" and Pc: "P c" by auto
    show ?case
    proof
      fix k
      from sim[OF IH Pc, of k] IH show "\<alpha> k (foldl nxt b0 (cs @ [c])) \<in> reach initL LC stepL"
        by (auto intro: reach.succ)
    qed
  qed
  then show ?thesis by simp
qed

text \<open>The two runs of separation as one run of pairs: the second run does only the commands
  the purge keeps.\<close>
definition pnext :: "('s \<Rightarrow> 'c \<Rightarrow> 's option) \<Rightarrow> ('c \<Rightarrow> bool) \<Rightarrow> 's \<times> 's \<Rightarrow> 'c \<Rightarrow> 's \<times> 's" where
  "pnext step kept b c = (dflt (fst b) (step (fst b) c), if kept c then dflt (snd b) (step (snd b) c) else snd b)"

lemma foldl_pnext: "foldl (pnext step kept) (i, i) cs = (run i step cs, run i step (filter kept cs))"
  by (induction cs rule: rev_induct) (simp_all add: pnext_def)

end
