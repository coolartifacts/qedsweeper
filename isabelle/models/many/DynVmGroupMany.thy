(* VMs at runtime with a node VM per security group, with any number of slots, owners and
   groups (src/models/dynvm.rs, DynVm::per_group). grp maps each owner to its group; the N of
   group g acts only on slots whose owner is in g, and the crypto component does not pad.
   Otherwise as DynVmMany.thy. The theorem sep_group_sound gives separation for every owner,
   every N and C (each group sees nothing of the other groups) from the two lists the checker
   accepted for one slot (DynVmGroupSlot.thy). *)

theory DynVmGroupMany
  imports Models.DynVmGroupSlot SlotLocal
begin

type_synonym frame = "nat \<times> nat"

record bst =
  bfs :: "frame \<Rightarrow> nat"
  bcont :: "frame \<Rightarrow> nat"
  bown :: "nat \<Rightarrow> nat option"
  bbas :: "nat \<Rightarrow> frame option"
  bvio :: "nat \<Rightarrow> frame option"
  bgrw :: "nat \<Rightarrow> frame option"
  bmgr :: "nat \<Rightarrow> frame option"
  bnmp :: "nat \<Rightarrow> frame option"
  bgf :: "nat \<Rightarrow> bool"

datatype bcmd = BCreate nat nat | BDestroy nat | BGrow nat | BShrink nat | BWrite nat area nat
  | BNWrite nat nat nat | BNCopy nat nat nat

datatype bparty = BOwner nat | BN nat | BC

context
  fixes grp :: "nat \<Rightarrow> nat"
begin

definition bpool :: "nat \<Rightarrow> frame list" where "bpool k = [(k, 0), (k, 1), (k, 2)]"

definition bfree :: "bst \<Rightarrow> nat \<Rightarrow> nat" where
  "bfree s k = length (filter (\<lambda>f. bfs s f = 0) (bpool k))"

definition btake :: "bst \<Rightarrow> nat \<Rightarrow> frame \<Rightarrow> bst" where
  "btake s k f = s\<lparr>bfs := (bfs s)(f := Suc k), bcont := (bcont s)(f := 0)\<rparr>"

definition balloc :: "bst \<Rightarrow> nat \<Rightarrow> (bst \<times> frame) option" where
  "balloc s k = map_option (\<lambda>f. (btake s k f, f)) (find (\<lambda>f. bfs s f = 0) (bpool k))"

text \<open>Through the crypto component without padding: a message becomes garbage (3) for the pod,
  an empty page stays empty.\<close>
definition bnval :: "bst \<Rightarrow> frame \<Rightarrow> nat \<Rightarrow> nat" where
  "bnval s f x = (if (\<exists>j. bvio s j = Some f) \<and> x \<noteq> 0 then 3 else x)"

text \<open>Slot k is served by the N of group g: its owner is in g.\<close>
definition bnby :: "bst \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bnby s g k \<longleftrightarrow> (case bown s k of None \<Rightarrow> False | Some o' \<Rightarrow> grp o' = g)"

definition bslot_of :: "bst \<Rightarrow> nat \<Rightarrow> nat option" where
  "bslot_of s o' = (if \<exists>k. bown s k = Some o' then Some (LEAST k. bown s k = Some o') else None)"

definition barea :: "bst \<Rightarrow> nat \<Rightarrow> area \<Rightarrow> frame option" where
  "barea s k a = (case a of ABase \<Rightarrow> bbas s k | AGrow \<Rightarrow> bmgr s k | AVirtio \<Rightarrow> bvio s k)"

fun bstep :: "bst \<Rightarrow> bcmd \<Rightarrow> bst option" where
  "bstep s (BCreate k o') = (if bown s k \<noteq> None \<or> bslot_of s o' \<noteq> None \<or> bfree s k < 2 then None else
     (case balloc s k of None \<Rightarrow> None | Some (s1, b) \<Rightarrow>
      (case balloc s1 k of None \<Rightarrow> None | Some (s2, v) \<Rightarrow>
        Some (s2\<lparr>bown := (bown s2)(k := Some o'), bbas := (bbas s2)(k := Some b), bvio := (bvio s2)(k := Some v),
                 bgrw := (bgrw s2)(k := None), bmgr := (bmgr s2)(k := None), bgf := (bgf s2)(k := False),
                 bnmp := (bnmp s2)(k := Some v)\<rparr>))))"
| "bstep s (BDestroy k) = (if bown s k = None then None else
     Some (s\<lparr>bfs := foldl (\<lambda>m f. m(f := 0)) (bfs s) (List.map_filter id [bbas s k, bvio s k, bgrw s k]),
             bown := (bown s)(k := None), bbas := (bbas s)(k := None), bvio := (bvio s)(k := None),
             bgrw := (bgrw s)(k := None), bmgr := (bmgr s)(k := None), bgf := (bgf s)(k := False),
             bnmp := (bnmp s)(k := None)\<rparr>))"
| "bstep s (BGrow o') = (case bslot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow> if bgrw s k \<noteq> None then None else
     (case balloc s k of
        Some (s1, f) \<Rightarrow> Some (s1\<lparr>bgrw := (bgrw s1)(k := Some f), bmgr := (bmgr s1)(k := Some f),
                                  bgf := (bgf s1)(k := False)\<rparr>)
      | None \<Rightarrow> Some (s\<lparr>bgf := (bgf s)(k := True)\<rparr>)))"
| "bstep s (BShrink o') = (case bslot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow>
     (case bgrw s k of None \<Rightarrow> None | Some f \<Rightarrow>
       Some (s\<lparr>bfs := (bfs s)(f := 0), bgrw := (bgrw s)(k := None), bmgr := (bmgr s)(k := None)\<rparr>)))"
| "bstep s (BWrite o' a x) = (case bslot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow>
     (case barea s k a of None \<Rightarrow> None | Some f \<Rightarrow> Some (s\<lparr>bcont := (bcont s)(f := x)\<rparr>)))"
| "bstep s (BNWrite g k x) = (case bnmp s k of None \<Rightarrow> None | Some f \<Rightarrow> if \<not> bnby s g k then None else
     Some (s\<lparr>bcont := (bcont s)(f := bnval s f x)\<rparr>))"
| "bstep s (BNCopy g a b) = (if \<not> (bnby s g a \<and> bnby s g b) then None else
     case (bnmp s a, bnmp s b) of (Some fr, Some t) \<Rightarrow>
     Some (s\<lparr>bcont := (bcont s)(t := bnval s t (bcont s fr))\<rparr>) | _ \<Rightarrow> None)"

definition binit :: bst where
  "binit = \<lparr>bfs = (\<lambda>_. 0), bcont = (\<lambda>_. 0), bown = (\<lambda>_. None), bbas = (\<lambda>_. None), bvio = (\<lambda>_. None),
     bgrw = (\<lambda>_. None), bmgr = (\<lambda>_. None), bnmp = (\<lambda>_. None), bgf = (\<lambda>_. False)\<rparr>"

fun bactor :: "bcmd \<Rightarrow> bparty" where
  "bactor (BCreate _ _) = BC" | "bactor (BDestroy _) = BC"
| "bactor (BGrow o') = BOwner o'" | "bactor (BShrink o') = BOwner o'" | "bactor (BWrite o' _ _) = BOwner o'"
| "bactor (BNWrite g _ _) = BN g" | "bactor (BNCopy g _ _) = BN g"

text \<open>The group of a party; C belongs to none.\<close>
fun meof :: "bparty \<Rightarrow> nat option" where
  "meof (BOwner o') = Some (grp o')" | "meof (BN g) = Some g" | "meof BC = None"

text \<open>Inside a group everything may flow, C may influence everyone, nothing else.\<close>
definition bflows :: "bparty \<Rightarrow> bparty \<Rightarrow> bool" where
  "bflows a b \<longleftrightarrow> a = b \<or> a = BC \<or> (meof a \<noteq> None \<and> meof a = meof b)"

fun breal :: "bcmd \<Rightarrow> bool" where
  "breal (BWrite _ _ x) = (x \<le> 2)" | "breal (BNWrite _ _ x) = (x \<le> 2)" | "breal _ = True"

datatype bview_t = BVPod "(nat \<times> nat option \<times> nat \<times> bool) option"
  | BVNode "nat \<Rightarrow> nat option \<times> (bool \<times> nat) option" | BVCtl "nat \<Rightarrow> nat option"

definition bpodview :: "bst \<Rightarrow> nat \<Rightarrow> nat \<times> nat option \<times> nat \<times> bool" where
  "bpodview s k = (let cont = map_option (bcont s) in
     (dflt 0 (cont (bbas s k)), cont (bmgr s k), dflt 0 (cont (bvio s k)), bgf s k))"

text \<open>Without padding N sees whether a pod's message is there.\<close>
definition bnview :: "bst \<Rightarrow> nat \<Rightarrow> (bool \<times> nat) option" where
  "bnview s k = map_option (\<lambda>f. let x = bcont s f in
     if (\<exists>j. bvio s j = Some f) \<and> (x = 1 \<or> x = 2) then (True, 0) else (False, x)) (bnmp s k)"

fun bview :: "bparty \<Rightarrow> bst \<Rightarrow> bview_t" where
  "bview (BOwner o') s = BVPod (map_option (bpodview s) (bslot_of s o'))"
| "bview (BN g) s = BVNode (\<lambda>k. (bown s k, if bnby s g k then bnview s k else None))"
| "bview BC s = BVCtl (bown s)"

section \<open>Slot k as the one-slot model sees it\<close>

definition rrel :: "nat \<Rightarrow> frame option \<Rightarrow> nat option" where
  "rrel k = map_option (\<lambda>f. if fst f = k \<and> snd f < 3 then snd f else 7)"

definition fsrel :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fsrel k v = (if v = 0 then 0 else if v = Suc k then 1 else 2)"

definition aown :: "nat option \<Rightarrow> nat option \<Rightarrow> nat" where
  "aown m v = (case v of None \<Rightarrow> 0 | Some o' \<Rightarrow> if Some (grp o') = m then 1 else 2)"

definition al1 :: "nat option \<Rightarrow> nat \<Rightarrow> bst \<Rightarrow> ls" where
  "al1 m k s = \<lparr>lown = aown m (bown s k),
     lfs = [fsrel k (bfs s (k, 0)), fsrel k (bfs s (k, 1)), fsrel k (bfs s (k, 2))],
     lcont = [bcont s (k, 0), bcont s (k, 1), bcont s (k, 2)],
     lbas = rrel k (bbas s k), lvio = rrel k (bvio s k), lgrw = rrel k (bgrw s k), lmgr = rrel k (bmgr s k),
     lnmp = rrel k (bnmp s k), lgf = bgf s k\<rparr>"

definition alp :: "nat option \<Rightarrow> nat \<Rightarrow> bst \<times> bst \<Rightarrow> lp" where
  "alp m k b = \<lparr>l1 = al1 m k (fst b), l2 = al1 m k (snd b), leq = (bown (fst b) k = bown (snd b) k)\<rparr>"

fun obsof :: "bparty \<Rightarrow> nat" where "obsof (BOwner _) = 0" | "obsof (BN _) = 0" | "obsof BC = 2"

lemma al1_sel [simp]:
  "lown (al1 m k s) = aown m (bown s k)" "lbas (al1 m k s) = rrel k (bbas s k)"
  "lvio (al1 m k s) = rrel k (bvio s k)" "lgrw (al1 m k s) = rrel k (bgrw s k)"
  "lmgr (al1 m k s) = rrel k (bmgr s k)" "lnmp (al1 m k s) = rrel k (bnmp s k)" "lgf (al1 m k s) = bgf s k"
  by (simp_all add: al1_def)

lemma less3: "i < (3::nat) \<Longrightarrow> i = 0 \<or> i = 1 \<or> i = 2" by arith
lemma less3E: "i < (3::nat) \<Longrightarrow> (i = 0 \<Longrightarrow> R) \<Longrightarrow> (i = 1 \<Longrightarrow> R) \<Longrightarrow> (i = 2 \<Longrightarrow> R) \<Longrightarrow> R"
  using less3 by blast

lemma lfs_nth: "i < 3 \<Longrightarrow> lfs (al1 m k s) ! i = fsrel k (bfs s (k, i))"
  by (erule less3E) (simp_all add: al1_def)

lemma lcont_nth: "i < 3 \<Longrightarrow> lcont (al1 m k s) ! i = bcont s (k, i)"
  by (erule less3E) (simp_all add: al1_def)

lemma fsrel_0 [simp]: "fsrel k v = 0 \<longleftrightarrow> v = 0" by (simp add: fsrel_def)
lemma fsrel_Suc [simp]: "fsrel k (Suc k) = 1" by (simp add: fsrel_def)
lemma aown_0 [simp]: "aown m v = 0 \<longleftrightarrow> v = None" by (simp add: aown_def split: option.splits)
lemma aown_None [simp]: "aown m None = 0" by (simp add: aown_def)
lemma aown_Some [simp]: "aown m (Some o') = (if Some (grp o') = m then 1 else 2)" by (simp add: aown_def)

section \<open>Pointers stay in their region\<close>

definition inreg :: "nat \<Rightarrow> frame option \<Rightarrow> bool" where
  "inreg k p \<longleftrightarrow> pred_option (\<lambda>f. fst f = k \<and> snd f < 3) p"

definition ptrs :: "bst \<Rightarrow> bool" where
  "ptrs s \<longleftrightarrow> (\<forall>j. inreg j (bbas s j) \<and> inreg j (bvio s j) \<and> inreg j (bgrw s j) \<and> inreg j (bmgr s j) \<and> inreg j (bnmp s j))"

lemma inreg_rrel: "pred_option (\<lambda>i. i < 3) (rrel k p) \<Longrightarrow> inreg k p"
  by (cases p) (auto simp: rrel_def inreg_def split: if_splits)

lemma rrel_in: "inreg k p \<Longrightarrow> rrel k p = map_option snd p"
  by (cases p) (auto simp: rrel_def inreg_def)

lemma inreg_Some [simp]: "inreg k (Some f) \<longleftrightarrow> fst f = k \<and> snd f < 3"
  by (simp add: inreg_def)

lemma rrel_None [simp]: "rrel k p = None \<longleftrightarrow> p = None" by (simp add: rrel_def)
lemma rrel_None' [simp]: "rrel k None = None" by (simp add: rrel_def)

lemma rrel_Some_k [simp]: "i < 3 \<Longrightarrow> rrel k (Some (k, i)) = Some i" by (simp add: rrel_def)

lemma ptrs_of: "(\<And>j. wfl (al1 m j s)) \<Longrightarrow> ptrs s"
  unfolding ptrs_def by (auto simp: wfl_def intro!: inreg_rrel)

lemma ptrs_D: "ptrs s \<Longrightarrow> inreg j (bbas s j) \<and> inreg j (bvio s j) \<and> inreg j (bgrw s j) \<and> inreg j (bmgr s j) \<and> inreg j (bnmp s j)"
  by (simp add: ptrs_def)

lemma in_reg_pair: "inreg j p \<Longrightarrow> p = Some f \<Longrightarrow> f = (j, snd f) \<and> snd f < 3"
  by (cases f) auto

lemma iv_local: "ptrs s \<Longrightarrow> (\<exists>j. bvio s j = Some (k, i)) \<longleftrightarrow> bvio s k = Some (k, i)"
  using ptrs_D[of s] by (metis fst_conv inreg_Some)

section \<open>A step on another slot leaves slot k as it is\<close>

definition bsl :: "nat \<Rightarrow> bst \<Rightarrow> nat option \<times> frame option \<times> frame option \<times> frame option \<times> frame option
    \<times> frame option \<times> bool \<times> (nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat)" where
  "bsl k s = (bown s k, bbas s k, bvio s k, bgrw s k, bmgr s k, bnmp s k, bgf s k, \<lambda>i. bfs s (k, i), \<lambda>i. bcont s (k, i))"

lemma al1_bsl: "bsl k s' = bsl k s \<Longrightarrow> al1 m k s' = al1 m k s"
  by (simp add: bsl_def al1_def fun_eq_iff)

lemma balloc_some: "balloc s k = Some (s', f) \<Longrightarrow> f = (k, snd f) \<and> snd f < 3 \<and> s' = btake s k f"
  by (auto simp: balloc_def bpool_def split: if_splits)

lemma bsl_alloc: "j \<noteq> k \<Longrightarrow> balloc s j = Some (s', f) \<Longrightarrow> bsl k s' = bsl k s"
  by (drule balloc_some) (auto simp: bsl_def btake_def)

lemma foldl_other: "\<forall>f \<in> set fs. fst f \<noteq> k \<Longrightarrow> foldl (\<lambda>m f. m(f := 0)) g fs (k, i) = g (k, i)"
  by (induction fs arbitrary: g) auto

lemma mf_reg: "inreg j a \<Longrightarrow> inreg j b \<Longrightarrow> inreg j c \<Longrightarrow> f \<in> set (List.map_filter id [a, b, c]) \<Longrightarrow>
    fst f = j \<and> snd f < 3"
  by (auto simp: map_filter_simps inreg_def split: option.splits)

lemma upd_other [simp]: "fst f \<noteq> k \<Longrightarrow> (g(f := v)) (k, i) = g (k, i)"
  by (cases f) auto

fun tgt :: "bst \<Rightarrow> bcmd \<Rightarrow> nat option" where
  "tgt s (BCreate k o') = (if bslot_of s o' \<noteq> None then None else Some k)"
| "tgt s (BDestroy k) = Some k"
| "tgt s (BGrow o') = bslot_of s o'"
| "tgt s (BShrink o') = bslot_of s o'"
| "tgt s (BWrite o' _ _) = bslot_of s o'"
| "tgt s (BNWrite g k _) = (if bnby s g k then Some k else None)"
| "tgt s (BNCopy g a b) = (if bnmp s a \<noteq> None \<and> bnby s g a \<and> bnby s g b then Some b else None)"

lemma slot_of_own: "bslot_of s o' = Some k \<Longrightarrow> bown s k = Some o'"
  by (auto simp: bslot_of_def split: if_splits intro: LeastI_ex)

lemma u_create: "j \<noteq> k \<Longrightarrow> bstep s (BCreate j o') = Some s'' \<Longrightarrow> bsl k s'' = bsl k s"
proof -
  assume jk: "j \<noteq> k" and st: "bstep s (BCreate j o') = Some s''"
  show ?thesis
  proof (cases "balloc s j")
    case None with st show ?thesis by (simp split: if_splits)
  next
    case (Some p1)
    obtain s1 b where p1: "p1 = (s1, b)" by (cases p1)
    show ?thesis
    proof (cases "balloc s1 j")
      case None with st \<open>balloc s j = Some p1\<close> p1 show ?thesis by (simp split: if_splits)
    next
      case (Some p2)
      obtain s2 v where p2: "p2 = (s2, v)" by (cases p2)
      from st \<open>balloc s j = Some p1\<close> p1 \<open>balloc s1 j = Some p2\<close> p2 have s'':
        "s'' = s2\<lparr>bown := (bown s2)(j := Some o'), bbas := (bbas s2)(j := Some b), bvio := (bvio s2)(j := Some v),
                 bgrw := (bgrw s2)(j := None), bmgr := (bmgr s2)(j := None), bgf := (bgf s2)(j := False),
                 bnmp := (bnmp s2)(j := Some v)\<rparr>"
        by (simp split: if_splits)
      have "bsl k s'' = bsl k s2" using jk by (simp add: s'' bsl_def)
      also have "\<dots> = bsl k s1" using bsl_alloc[OF jk] \<open>balloc s1 j = Some p2\<close> p2 by simp
      also have "\<dots> = bsl k s" using bsl_alloc[OF jk] \<open>balloc s j = Some p1\<close> p1 by simp
      finally show ?thesis .
    qed
  qed
qed

lemma u_grow: "j \<noteq> k \<Longrightarrow> bslot_of s o' = Some j \<Longrightarrow> bstep s (BGrow o') = Some s'' \<Longrightarrow> bsl k s'' = bsl k s"
proof -
  assume jk: "j \<noteq> k" and sl: "bslot_of s o' = Some j" and st: "bstep s (BGrow o') = Some s''"
  show ?thesis
  proof (cases "balloc s j")
    case None with st sl jk show ?thesis by (auto simp: bsl_def split: if_splits)
  next
    case (Some p1)
    obtain s1 f where p1: "p1 = (s1, f)" by (cases p1)
    from st sl Some p1 have s'': "s'' = s1\<lparr>bgrw := (bgrw s1)(j := Some f), bmgr := (bmgr s1)(j := Some f),
        bgf := (bgf s1)(j := False)\<rparr>" by (simp split: if_splits)
    have "bsl k s'' = bsl k s1" using jk by (simp add: s'' bsl_def)
    also have "\<dots> = bsl k s" using bsl_alloc[OF jk] Some p1 by simp
    finally show ?thesis .
  qed
qed

lemma untouched:
  assumes P: "ptrs s" and T: "tgt s c \<noteq> Some k"
  shows "bsl k (dflt s (bstep s c)) = bsl k s"
proof (cases "bstep s c")
  case None then show ?thesis by (simp add: dflt_def)
next
  case (Some s'')
  then have d: "dflt s (bstep s c) = s''" by (simp add: dflt_def)
  have "bsl k s'' = bsl k s"
  proof (cases c)
    case (BCreate j o')
    with T Some have "j \<noteq> k" by (auto split: if_splits)
    with Some BCreate show ?thesis by (simp add: u_create)
  next
    case (BDestroy j)
    with T have jk: "j \<noteq> k" by simp
    from ptrs_D[OF P, of j] have fr: "\<forall>f \<in> set (List.map_filter id [bbas s j, bvio s j, bgrw s j]). fst f \<noteq> k"
      using mf_reg jk by blast
    from Some BDestroy have s'': "s'' = s\<lparr>bfs := foldl (\<lambda>m f. m(f := 0)) (bfs s) (List.map_filter id [bbas s j, bvio s j, bgrw s j]),
             bown := (bown s)(j := None), bbas := (bbas s)(j := None), bvio := (bvio s)(j := None),
             bgrw := (bgrw s)(j := None), bmgr := (bmgr s)(j := None), bgf := (bgf s)(j := False),
             bnmp := (bnmp s)(j := None)\<rparr>" by (simp del: map_filter_simps split: if_splits)
    have "\<And>i. foldl (\<lambda>m f. m(f := 0)) (bfs s) (List.map_filter id [bbas s j, bvio s j, bgrw s j]) (k, i) = bfs s (k, i)"
      by (rule foldl_other[OF fr])
    with jk show ?thesis unfolding s'' bsl_def by (simp del: map_filter_simps add: fun_eq_iff)
  next
    case (BGrow o')
    with T Some obtain j where "bslot_of s o' = Some j" "j \<noteq> k" by (auto split: option.splits)
    with Some BGrow show ?thesis by (simp add: u_grow)
  next
    case (BShrink o')
    with T Some obtain j f where sl: "bslot_of s o' = Some j" "j \<noteq> k" "bgrw s j = Some f"
      by (auto split: option.splits)
    with ptrs_D[OF P, of j] have "fst f \<noteq> k" by auto
    with Some BShrink sl show ?thesis by (auto simp: bsl_def fun_eq_iff)
  next
    case (BWrite o' a x)
    with T Some obtain j f where sl: "bslot_of s o' = Some j" "j \<noteq> k" "barea s j a = Some f"
      by (auto split: option.splits)
    with ptrs_D[OF P, of j] have "fst f \<noteq> k" by (cases a) (auto simp: barea_def)
    with Some BWrite sl show ?thesis by (auto simp: bsl_def fun_eq_iff)
  next
    case (BNWrite g j x)
    with Some obtain f where nm: "bnmp s j = Some f" and bj: "bnby s g j" by (auto split: option.splits if_splits)
    with T BNWrite have jk: "j \<noteq> k" by simp
    from ptrs_D[OF P, of j] nm jk have "fst f \<noteq> k" by auto
    then show ?thesis using Some BNWrite nm bj by (auto simp: bsl_def fun_eq_iff)
  next
    case (BNCopy g a b)
    with Some obtain fr f where nm: "bnmp s a = Some fr" "bnmp s b = Some f" and bg: "bnby s g a" "bnby s g b"
      by (auto split: option.splits if_splits)
    with T BNCopy have "b \<noteq> k" by auto
    with ptrs_D[OF P, of b] nm have "fst f \<noteq> k" by auto
    with Some BNCopy nm bg show ?thesis by (auto simp: bsl_def fun_eq_iff)
  qed
  then show ?thesis by (simp add: d)
qed

section \<open>A step on slot k is a step of the one-slot model\<close>

fun lcof :: "nat option \<Rightarrow> bcmd \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gcmd" where
  "lcof m (BCreate k o') e x1 x2 = GCreate (Some (grp o') = m) e"
| "lcof m (BDestroy k) e x1 x2 = GDestroy"
| "lcof m (BGrow o') e x1 x2 = GGrow (Some (grp o') = m)"
| "lcof m (BShrink o') e x1 x2 = GShrink (Some (grp o') = m)"
| "lcof m (BWrite o' a x) e x1 x2 = GWrite (Some (grp o') = m) a x"
| "lcof m (BNWrite g k x) e x1 x2 = GNWrite (Some g = m) x"
| "lcof m (BNCopy g a b) e x1 x2 = (if a = b then GSelf (Some g = m) else GInj (Some g = m) x1 x2)"

fun srcval :: "bst \<Rightarrow> bcmd \<Rightarrow> nat" where
  "srcval s (BNCopy g a b) = (case bnmp s a of Some f \<Rightarrow> bcont s f | None \<Rightarrow> 0)"
| "srcval s _ = 0"

lemma lfree_al1: "lfree (al1 m k s) = bfree s k"
  by (simp add: lfree_def bfree_def bpool_def lfs_nth)

lemma al1_take: "i < 3 \<Longrightarrow> al1 m k (btake s k (k, i)) =
    (al1 m k s)\<lparr>lfs := (lfs (al1 m k s))[i := 1], lcont := (lcont (al1 m k s))[i := 0]\<rparr>"
  by (erule less3E) (simp_all add: al1_def btake_def)

lemma lalloc_al1: "lalloc (al1 m k s) = map_option (\<lambda>(s', f). (al1 m k s', snd f)) (balloc s k)"
  by (simp add: lalloc_def balloc_def bpool_def lfs_nth al1_take)

lemma al1_cont: "i < 3 \<Longrightarrow> al1 m k (s\<lparr>bcont := (bcont s)((k, i) := x)\<rparr>) =
    (al1 m k s)\<lparr>lcont := (lcont (al1 m k s))[i := x]\<rparr>"
  by (erule less3E) (simp_all add: al1_def)

lemma al1_fs0: "i < 3 \<Longrightarrow> al1 m k (s\<lparr>bfs := (bfs s)((k, i) := 0), bgrw := (bgrw s)(k := None), bmgr := (bmgr s)(k := None)\<rparr>) =
    (al1 m k s)\<lparr>lfs := (lfs (al1 m k s))[i := 0], lgrw := None, lmgr := None\<rparr>"
  by (erule less3E) (simp_all add: al1_def)

lemma lnval_al1: "ptrs s \<Longrightarrow> i < 3 \<Longrightarrow> gnval (al1 m k s) i x = bnval s (k, i) x"
proof -
  assume P: "ptrs s" and i: "i < 3"
  have r: "rrel k (bvio s k) = Some i \<longleftrightarrow> bvio s k = Some (k, i)"
    using ptrs_D[OF P, of k] i by (cases "bvio s k") (auto simp: rrel_def)
  show ?thesis by (simp add: gnval_def bnval_def iv_local[OF P] r)
qed

lemma fs_foldl: "\<forall>f \<in> set fs. fst f = k \<and> snd f < 3 \<Longrightarrow>
   [fsrel k (foldl (\<lambda>m f. m(f := 0)) g fs (k, 0)), fsrel k (foldl (\<lambda>m f. m(f := 0)) g fs (k, Suc 0)),
    fsrel k (foldl (\<lambda>m f. m(f := 0)) g fs (k, 2))]
   = foldl (\<lambda>m f. m[f := 0]) [fsrel k (g (k, 0)), fsrel k (g (k, Suc 0)), fsrel k (g (k, 2))] (map snd fs)"
proof (induction fs arbitrary: g)
  case Nil then show ?case by simp
next
  case (Cons f fs)
  obtain j where f: "f = (k, j)" "j < 3" using Cons.prems by (cases f) auto
  have "[fsrel k ((g(f := 0)) (k, 0)), fsrel k ((g(f := 0)) (k, Suc 0)), fsrel k ((g(f := 0)) (k, 2))]
        = [fsrel k (g (k, 0)), fsrel k (g (k, Suc 0)), fsrel k (g (k, 2))][snd f := 0]"
    using f by (auto elim: less3E)
  with Cons show ?case by simp
qed

lemma mf_snd: "inreg k a \<Longrightarrow> inreg k b \<Longrightarrow> inreg k c \<Longrightarrow>
    map snd (List.map_filter id [a, b, c]) = List.map_filter id [rrel k a, rrel k b, rrel k c]"
  by (simp add: rrel_in map_filter_simps split: option.splits)

lemma t_create:
  assumes P: "ptrs s" and sl: "bslot_of s o' = None"
  shows "gstep1 r (al1 m k s) (GCreate (Some (grp o') = m) e) = map_option (al1 m k) (bstep s (BCreate k o'))"
proof (cases "bown s k \<noteq> None \<or> bfree s k < 2")
  case True then show ?thesis by (auto simp: lfree_al1 sl)
next
  case False
  then have g: "bown s k = None" "\<not> bfree s k < 2" by auto
  show ?thesis
  proof (cases "balloc s k")
    case None then show ?thesis using g by (simp add: lfree_al1 lalloc_al1 sl)
  next
    case (Some p1)
    obtain s1 b where p1: "p1 = (s1, b)" by (cases p1)
    from balloc_some[of s k s1 b] Some p1 have b: "b = (k, snd b)" "snd b < 3" by auto
    show ?thesis
    proof (cases "balloc s1 k")
      case None then show ?thesis using g Some p1 by (simp add: lfree_al1 lalloc_al1 sl)
    next
      case (Some p2)
      obtain s2 v where p2: "p2 = (s2, v)" by (cases p2)
      from balloc_some[of s1 k s2 v] Some p2 have v: "v = (k, snd v)" "snd v < 3" by auto
      have "rrel k (Some b) = Some (snd b)" "rrel k (Some v) = Some (snd v)"
        using b v by (metis rrel_Some_k)+
      then show ?thesis using g \<open>balloc s k = Some p1\<close> p1 Some p2
        by (simp add: lfree_al1 lalloc_al1 sl) (cases m; simp add: al1_def)
    qed
  qed
qed

lemma t_destroy:
  assumes P: "ptrs s"
  shows "gstep1 r (al1 m k s) GDestroy = map_option (al1 m k) (bstep s (BDestroy k))"
proof -
  from ptrs_D[OF P, of k] have r: "inreg k (bbas s k)" "inreg k (bvio s k)" "inreg k (bgrw s k)" by auto
  have fr: "\<forall>f \<in> set (List.map_filter id [bbas s k, bvio s k, bgrw s k]). fst f = k \<and> snd f < 3"
    using mf_reg[OF r] by blast
  show ?thesis
    by (simp del: map_filter_simps add: fs_foldl[OF fr] mf_snd[OF r] al1_def)
qed

lemma t_grow:
  assumes P: "ptrs s" and sl: "bslot_of s o' = Some k"
  shows "gstep1 r (al1 m k s) (GGrow (Some (grp o') = m)) = map_option (al1 m k) (bstep s (BGrow o'))"
proof -
  have own: "bown s k = Some o'" using slot_of_own[OF sl] .
  then have mt: "lmatch (Some (grp o') = m) (al1 m k s)" by (simp add: lmatch_def)
  show ?thesis
  proof (cases "balloc s k")
    case None then show ?thesis using mt sl by (simp add: lalloc_al1) (simp add: al1_def)
  next
    case (Some p1)
    obtain s1 f where p1: "p1 = (s1, f)" by (cases p1)
    from balloc_some[of s k s1 f] Some p1 have f: "f = (k, snd f)" "snd f < 3" by auto
    then have "rrel k (Some f) = Some (snd f)" by (metis rrel_Some_k)
    then show ?thesis using mt sl Some p1 by (simp add: lalloc_al1) (simp add: al1_def)
  qed
qed

lemma t_shrink:
  assumes P: "ptrs s" and sl: "bslot_of s o' = Some k"
  shows "gstep1 r (al1 m k s) (GShrink (Some (grp o') = m)) = map_option (al1 m k) (bstep s (BShrink o'))"
proof -
  have "bown s k = Some o'" using slot_of_own[OF sl] .
  then have mt: "lmatch (Some (grp o') = m) (al1 m k s)" by (simp add: lmatch_def)
  show ?thesis
  proof (cases "bgrw s k")
    case None then show ?thesis using mt sl by simp
  next
    case (Some f)
    with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases f) auto
    show ?thesis using mt sl Some f by (simp add: al1_fs0)
  qed
qed

lemma larea_al1: "ptrs s \<Longrightarrow> larea (al1 m k s) a = map_option snd (barea s k a)"
  using ptrs_D[of s k] by (cases a) (simp_all add: larea_def barea_def rrel_in)

lemma t_write:
  assumes P: "ptrs s" and sl: "bslot_of s o' = Some k"
  shows "gstep1 r (al1 m k s) (GWrite (Some (grp o') = m) a x) = map_option (al1 m k) (bstep s (BWrite o' a x))"
proof -
  have "bown s k = Some o'" using slot_of_own[OF sl] .
  then have mt: "lmatch (Some (grp o') = m) (al1 m k s)" by (simp add: lmatch_def)
  show ?thesis
  proof (cases "barea s k a")
    case None then show ?thesis using mt sl by (simp add: larea_al1[OF P])
  next
    case (Some f)
    with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases a; cases f) (auto simp: barea_def)
    show ?thesis using mt sl Some f by (simp add: larea_al1[OF P] al1_cont)
  qed
qed

lemma mt_by: "bnby s g k \<Longrightarrow> lmatch (Some g = m) (al1 m k s)"
  by (auto simp: lmatch_def bnby_def split: option.splits)

lemma t_nwrite:
  assumes P: "ptrs s" and bg: "bnby s g k"
  shows "gstep1 r (al1 m k s) (GNWrite (Some g = m) x) = map_option (al1 m k) (bstep s (BNWrite g k x))"
proof (cases "bnmp s k")
  case None then show ?thesis by (simp add: gput_def)
next
  case (Some f)
  with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases f) auto
  show ?thesis using Some f mt_by[OF bg] bg by (simp add: gput_def al1_cont lnval_al1[OF P])
qed

lemma t_self:
  assumes P: "ptrs s" and bg: "bnby s g k"
  shows "gstep1 r (al1 m k s) (GSelf (Some g = m)) = map_option (al1 m k) (bstep s (BNCopy g k k))"
proof (cases "bnmp s k")
  case None then show ?thesis using bg by simp
next
  case (Some f)
  with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases f) auto
  show ?thesis using Some f mt_by[OF bg] bg by (simp add: gput_def al1_cont lnval_al1[OF P] lcont_nth)
qed

lemma t_inj:
  assumes P: "ptrs s" and src: "bnmp s a = Some fr" and ba: "bnby s g a" and bg: "bnby s g k"
    and x: "(if r = 1 then x1 else x2) = bcont s fr"
  shows "gstep1 r (al1 m k s) (GInj (Some g = m) x1 x2) = map_option (al1 m k) (bstep s (BNCopy g a k))"
proof (cases "bnmp s k")
  case None then show ?thesis using src ba bg by (simp add: gput_def)
next
  case (Some f)
  with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases f) auto
  show ?thesis using Some f src ba bg mt_by[OF bg] x by (simp add: gput_def al1_cont lnval_al1[OF P])
qed

lemma touched:
  assumes P: "ptrs s" and T: "tgt s c = Some k" and x: "(if r = 1 then x1 else x2) = srcval s c"
  shows "gstep1 r (al1 m k s) (lcof m c e x1 x2) = map_option (al1 m k) (bstep s c)"
proof (cases c)
  case (BCreate j o')
  from T BCreate have sl: "bslot_of s o' = None" and jk: "j = k" by (auto split: if_splits)
  show ?thesis unfolding BCreate jk lcof.simps by (rule t_create[OF P sl])
next
  case (BDestroy j)
  from T BDestroy have jk: "j = k" by simp
  show ?thesis unfolding BDestroy jk lcof.simps by (rule t_destroy[OF P])
next
  case (BGrow o')
  from T BGrow have sl: "bslot_of s o' = Some k" by simp
  show ?thesis unfolding BGrow lcof.simps by (rule t_grow[OF P sl])
next
  case (BShrink o')
  from T BShrink have sl: "bslot_of s o' = Some k" by simp
  show ?thesis unfolding BShrink lcof.simps by (rule t_shrink[OF P sl])
next
  case (BWrite o' a v)
  from T BWrite have sl: "bslot_of s o' = Some k" by simp
  show ?thesis unfolding BWrite lcof.simps by (rule t_write[OF P sl])
next
  case (BNWrite g j v)
  from T BNWrite have jk: "j = k" and bg: "bnby s g k" by (auto split: if_splits)
  show ?thesis unfolding BNWrite jk lcof.simps by (rule t_nwrite[OF P bg])
next
  case (BNCopy g a b)
  with T obtain fr where src: "bnmp s a = Some fr" and bk: "b = k" and ba: "bnby s g a" and bg: "bnby s g k"
    by (auto split: if_splits)
  show ?thesis
  proof (cases "a = b")
    case True
    with bk have ak: "a = k" by simp
    show ?thesis unfolding BNCopy bk ak lcof.simps by (subst if_P[OF refl]) (rule t_self[OF P bg])
  next
    case False
    have xv: "(if r = 1 then x1 else x2) = bcont s fr" using x BNCopy src by simp
    from False bk have "a \<noteq> k" by simp
    then show ?thesis unfolding BNCopy bk lcof.simps by (subst if_not_P) (assumption, rule t_inj[OF P src ba bg xv])
  qed
qed

section \<open>Both runs, one slot\<close>

abbreviation bkept :: "bparty \<Rightarrow> bcmd \<Rightarrow> bool" where "bkept u c \<equiv> bflows (bactor c) u"

lemma kept_lc: "gkept (obsof u) (lcof (meof u) c e x1 x2) = bkept u c"
  by (cases c; cases u) (auto simp: bflows_def)

lemma dflt_map: "dflt (h a) (map_option h b) = h (dflt a b)"
  by (cases b) (simp_all add: dflt_def)

lemma le2: "x \<le> (2::nat) \<Longrightarrow> x = 0 \<or> x = 1 \<or> x = 2" by arith
lemma le3: "x \<le> (3::nat) \<Longrightarrow> x = 0 \<or> x = 1 \<or> x = 2 \<or> x = 3" by arith

lemma lc_in:
  assumes "breal c" "x1 \<le> 3" "x2 = x1"
  shows "lcof (meof u) c e x1 x2 \<in> set (gcmds (obsof u))"
proof (cases c)
  case (BWrite o' a x)
  with assms have "x \<le> 2" by simp
  then have "x = 0 \<or> x = 1 \<or> x = 2" by arith
  with BWrite show ?thesis by (cases u; cases a) (auto simp: gcmds_def)
next
  case (BNWrite g k x)
  with assms have "x \<le> 2" by simp
  then have "x = 0 \<or> x = 1 \<or> x = 2" by arith
  with BNWrite show ?thesis by (cases u) (auto simp: gcmds_def)
next
  case (BNCopy g a b)
  from assms have "x1 = 0 \<or> x1 = 1 \<or> x1 = 2 \<or> x1 = 3" by arith
  with BNCopy assms(3) show ?thesis by (cases u) (auto simp: gcmds_def)
qed (cases u; cases e; auto simp: gcmds_def)+

lemma own_nc: "\<not> (\<exists>k o'. c = BCreate k o') \<Longrightarrow> \<not> (\<exists>k. c = BDestroy k) \<Longrightarrow> bstep s c = Some s' \<Longrightarrow> bown s' = bown s"
  by (cases c) (auto split: option.splits if_splits prod.splits dest!: balloc_some simp: btake_def)

lemma own_create: "bstep s (BCreate k o') = Some s' \<Longrightarrow> bown s' k = Some o'"
  by (auto split: option.splits if_splits prod.splits)

lemma own_destroy: "bstep s (BDestroy k) = Some s' \<Longrightarrow> bown s' k = None"
  by (auto split: if_splits)

lemma destroy_None: "bstep s (BDestroy k) = None \<longleftrightarrow> bown s k = None"
  by simp

lemma slot_eq: "bown s = bown t \<Longrightarrow> bslot_of s = bslot_of t"
  by (simp add: bslot_of_def fun_eq_iff)

lemma good_facts:
  assumes G: "\<forall>j. ggood (obsof u) (alp (meof u) j (s, t))"
  shows "ptrs s" "ptrs t" "bown s = bown t" "\<forall>j. (bnmp s j = None) = (bnmp t j = None)"
    "\<forall>j i. i < 3 \<longrightarrow> bcont s (j, i) \<le> 3 \<and> bcont t (j, i) \<le> 3"
proof -
  from G have W: "\<And>j. wfl (al1 (meof u) j s) \<and> wfl (al1 (meof u) j t)" by (simp add: ggood_def alp_def)
  then show "ptrs s" "ptrs t" by (auto intro: ptrs_of)
  from G show "bown s = bown t" by (simp add: ggood_def alp_def fun_eq_iff)
  from G show "\<forall>j. (bnmp s j = None) = (bnmp t j = None)" by (simp add: ggood_def alp_def)
  show "\<forall>j i. i < 3 \<longrightarrow> bcont s (j, i) \<le> 3 \<and> bcont t (j, i) \<le> 3"
  proof (intro allI impI)
    fix j i :: nat assume i3: "i < 3"
    have Wj: "wfl (al1 (meof u) j s) \<and> wfl (al1 (meof u) j t)" by (rule W)
    show "bcont s (j, i) \<le> 3 \<and> bcont t (j, i) \<le> 3"
      apply (rule less3E[OF i3])
      using Wj by (simp_all add: wfl_def al1_def)
  qed
qed

lemma tgt_eq: "bown s = bown t \<Longrightarrow> \<forall>j. (bnmp s j = None) = (bnmp t j = None) \<Longrightarrow> tgt t c = tgt s c"
proof -
  assume o: "bown s = bown t" and n: "\<forall>j. (bnmp s j = None) = (bnmp t j = None)"
  have "bslot_of t = bslot_of s" using slot_eq[OF o] by simp
  moreover have "bnby t = bnby s" using o by (simp add: bnby_def fun_eq_iff)
  ultimately show ?thesis using n by (cases c) simp_all
qed

lemma srcval_le:
  assumes "ptrs s" "\<forall>j i. i < 3 \<longrightarrow> bcont s (j, i) \<le> 3"
  shows "srcval s c \<le> 3"
proof (cases c)
  case (BNCopy g a b)
  show ?thesis
  proof (cases "bnmp s a")
    case (Some f)
    with ptrs_D[OF assms(1), of a] obtain i where "f = (a, i)" "i < 3" by (cases f) auto
    with Some BNCopy assms(2) show ?thesis by simp
  qed (simp add: BNCopy)
qed simp_all

lemma alp_bsl: "bsl k s' = bsl k s \<Longrightarrow> bsl k t' = bsl k t \<Longrightarrow> alp m k (s', t') = alp m k (s, t)"
proof -
  assume a: "bsl k s' = bsl k s" and b: "bsl k t' = bsl k t"
  have "al1 m k s' = al1 m k s" by (rule al1_bsl[OF a])
  moreover have "al1 m k t' = al1 m k t" by (rule al1_bsl[OF b])
  moreover have "bown s' k = bown s k" "bown t' k = bown t k" using a b by (simp_all add: bsl_def)
  ultimately show ?thesis by (simp add: alp_def)
qed

lemma rrel_inj: "inreg k p \<Longrightarrow> inreg k q \<Longrightarrow> rrel k p = rrel k q \<Longrightarrow> p = q"
  by (cases p; cases q) (auto simp: rrel_in prod_eq_iff)

lemma fsrel_1: "fsrel k v = 1 \<longleftrightarrow> v = Suc k" by (simp add: fsrel_def)

lemma podview_al1: "ptrs s \<Longrightarrow> bpodview s k = lpodview (al1 m k s)"
proof -
  assume P: "ptrs s"
  from ptrs_D[OF P, of k] have r: "inreg k (bbas s k)" "inreg k (bvio s k)" "inreg k (bmgr s k)" by auto
  have c: "\<And>p. inreg k p \<Longrightarrow> map_option (\<lambda>f. lcont (al1 m k s) ! f) (rrel k p) = map_option (bcont s) p"
    by (case_tac p) (auto simp: rrel_in lcont_nth)
  show ?thesis using c[OF r(1)] c[OF r(2)] c[OF r(3)] by (simp add: bpodview_def lpodview_def Let_def)
qed

text \<open>N of the group copies from a slot of the group: the source is that pod's virtio page,
  whose content the group sees, so it is the same in both runs.\<close>
lemma nmp_vio: "ptrs s \<Longrightarrow> lstruct (al1 m a s) \<Longrightarrow> bnmp s a \<noteq> None \<Longrightarrow> bnmp s a = bvio s a"
proof -
  assume P: "ptrs s" and L: "lstruct (al1 m a s)" and n: "bnmp s a \<noteq> None"
  from L n have "rrel a (bnmp s a) = rrel a (bvio s a)" by (simp add: lstruct_def)
  with ptrs_D[OF P, of a] show ?thesis using rrel_inj by blast
qed

lemma src_eq:
  assumes G: "\<forall>j. ggood (obsof u) (alp (meof u) j (s, t))" and c: "c = BNCopy g a b"
    and m: "meof u = Some g" and T: "tgt s c = Some k"
  shows "srcval t c = srcval s c"
proof -
  note F = good_facts[OF G]
  from T c have ns: "bnmp s a \<noteq> None" and bg: "bnby s g a" by (auto split: if_splits)
  from ns F(4) have nt: "bnmp t a \<noteq> None" by auto
  from bg obtain o' where o: "bown s a = Some o'" "grp o' = g" by (auto simp: bnby_def split: option.splits)
  have ob: "obsof u = 0" using m by (cases u) auto
  have Ga: "ggood (obsof u) (alp (meof u) a (s, t))" using G by blast
  have own1: "lown (al1 (meof u) a s) = 1" using o m by simp
  from Ga ob own1 have pv: "lpodview (al1 (meof u) a s) = lpodview (al1 (meof u) a t)"
    by (simp add: ggood_def alp_def)
  from Ga have L: "lstruct (al1 (meof u) a s)" "lstruct (al1 (meof u) a t)" by (simp_all add: ggood_def alp_def)
  have vs: "bnmp s a = bvio s a" by (rule nmp_vio[OF F(1) L(1) ns])
  have vt: "bnmp t a = bvio t a" by (rule nmp_vio[OF F(2) L(2) nt])
  have "bpodview s a = bpodview t a" using pv podview_al1[OF F(1)] podview_al1[OF F(2)] by simp
  then have "dflt 0 (map_option (bcont s) (bvio s a)) = dflt 0 (map_option (bcont t) (bvio t a))"
    by (simp add: bpodview_def Let_def)
  then show ?thesis using c vs vt ns nt by (auto simp: dflt_def split: option.splits)
qed

lemma kept_copy: "bkept u (BNCopy g a b) \<Longrightarrow> meof u = Some g"
  by (cases u) (auto simp: bflows_def)

lemma sim:
  assumes G: "\<forall>j. ggood (obsof u) (alp (meof u) j (s, t))" and R: "breal c"
  shows "alp (meof u) k (pnext bstep (bkept u) (s, t) c) = alp (meof u) k (s, t) \<or>
    (\<exists>lc \<in> set (gcmds (obsof u)). gpstep (obsof u) (alp (meof u) k (s, t)) lc = Some (alp (meof u) k (pnext bstep (bkept u) (s, t) c)))"
proof -
  note F = good_facts[OF G]
  let ?m = "meof u" and ?o = "obsof u"
  let ?s' = "dflt s (bstep s c)" and ?t' = "if bkept u c then dflt t (bstep t c) else t"
  have pn: "pnext bstep (bkept u) (s, t) c = (?s', ?t')" by (simp add: pnext_def)
  have tt: "tgt t c = tgt s c" by (rule tgt_eq[OF F(3) F(4)])
  show ?thesis
  proof (cases "tgt s c = Some k")
    case False
    have "bsl k ?s' = bsl k s" using untouched[OF F(1) False] .
    moreover have "bsl k ?t' = bsl k t"
    proof -
      have ut: "tgt t c \<noteq> Some k" using False tt by simp
      show ?thesis using untouched[OF F(2) ut] by simp
    qed
    ultimately have "alp ?m k (?s', ?t') = alp ?m k (s, t)" by (rule alp_bsl)
    then show ?thesis by (simp add: pn)
  next
    case True
    define e where "e = (bown ?s' k = bown ?t' k)"
    define x1 where "x1 = srcval s c"
    define x2 where "x2 = (if bkept u c then srcval t c else x1)"
    let ?e = e
    let ?lc = "lcof ?m c e x1 x2"
    have x21: "x2 = x1"
    proof (cases "bkept u c")
      case True
      show ?thesis
      proof (cases c)
        case (BNCopy g a b)
        with True have "?m = Some g" by (simp add: kept_copy)
        with BNCopy G \<open>tgt s c = Some k\<close> have "srcval t c = srcval s c" by (intro src_eq) auto
        with True show ?thesis by (simp add: x1_def x2_def)
      qed (simp_all add: x1_def x2_def True)
    qed (simp add: x2_def)
    have mem: "?lc \<in> set (gcmds ?o)"
      using lc_in[OF R _ x21] srcval_le[OF F(1)] F(5) unfolding x1_def by blast
    have r1: "gstep1 1 (al1 ?m k s) ?lc = map_option (al1 ?m k) (bstep s c)"
      by (rule touched[OF F(1) True]) (simp add: x1_def)
    have r2: "bkept u c \<Longrightarrow> gstep1 2 (al1 ?m k t) ?lc = map_option (al1 ?m k) (bstep t c)"
      by (rule touched[OF F(2)]) (simp_all add: tt True x2_def)
    have kp: "gkept ?o ?lc = bkept u c" by (rule kept_lc)
    have l1': "dflt (al1 ?m k s) (gstep1 1 (al1 ?m k s) ?lc) = al1 ?m k ?s'" by (simp add: r1[simplified] dflt_map)
    have l2': "dflt (al1 ?m k t) (if gkept ?o ?lc then gstep1 2 (al1 ?m k t) ?lc else None) = al1 ?m k ?t'"
    proof (cases "bkept u c")
      case True then show ?thesis by (simp add: kp r2 dflt_map)
    next
      case False then show ?thesis by (simp add: kp dflt_def)
    qed
    let ?E = "(case ?lc of
            GCreate _ eqb \<Rightarrow> (if gstep1 1 (al1 ?m k s) ?lc \<noteq> None \<and> (if gkept ?o ?lc then gstep1 2 (al1 ?m k t) ?lc else None) \<noteq> None then True
               else if gstep1 1 (al1 ?m k s) ?lc = None \<and> (if gkept ?o ?lc then gstep1 2 (al1 ?m k t) ?lc else None) = None then bown s k = bown t k else eqb)
          | GDestroy \<Rightarrow> (if gstep1 1 (al1 ?m k s) ?lc = None \<and> (if gkept ?o ?lc then gstep1 2 (al1 ?m k t) ?lc else None) = None then bown s k = bown t k else True)
          | _ \<Rightarrow> bown s k = bown t k)"
    have tail: "\<not> (\<exists>j o'. c = BCreate j o') \<Longrightarrow> \<not> (\<exists>j. c = BDestroy j) \<Longrightarrow> ?E = ?e"
    proof -
      assume a: "\<not> (\<exists>j o'. c = BCreate j o')" and b: "\<not> (\<exists>j. c = BDestroy j)"
      have o1: "bown ?s' = bown s" using own_nc[OF a b, of s] by (cases "bstep s c") (auto simp: dflt_def)
      have o2: "bown ?t' = bown t" using own_nc[OF a b, of t] by (cases "bstep t c") (auto simp: dflt_def)
      have "?E = (bown s k = bown t k)" using a b by (cases c) (auto split: if_splits)
      then show ?thesis using o1 o2 unfolding e_def by simp
    qed
    have eqv: "?E = ?e"
    proof (cases c)
      case (BCreate j o')
      from True BCreate have jk: "j = k" by (simp split: if_splits)
      have kc: "bkept u c" using BCreate by (simp add: bflows_def)
      have r2c: "gstep1 2 (al1 ?m k t) ?lc = map_option (al1 ?m k) (bstep t c)" by (rule r2[OF kc])
      have lcf: "?lc = GCreate (Some (grp o') = ?m) e" using BCreate by simp
      have oc: "\<And>x y. bstep x c = Some y \<Longrightarrow> bown y k = Some o'" using BCreate jk own_create by blast
      show ?thesis
        apply (unfold r1 r2c kp)
        apply (unfold lcf)
        apply (cases "bstep s c"; cases "bstep t c")
           apply (simp_all add: kc e_def dflt_def oc)
        done
    next
      case (BDestroy j)
      from True BDestroy have jk: "j = k" by simp
      have kc: "bkept u c" using BDestroy by (simp add: bflows_def)
      have r2c: "gstep1 2 (al1 ?m k t) ?lc = map_option (al1 ?m k) (bstep t c)" by (rule r2[OF kc])
      have lcf: "?lc = GDestroy" using BDestroy by simp
      have oc: "\<And>x y. bstep x c = Some y \<Longrightarrow> bown y k = None" using BDestroy jk own_destroy by blast
      have on: "\<And>x. bstep x c = None \<Longrightarrow> bown x k = None" using BDestroy jk by (simp split: if_splits)
      show ?thesis
        apply (unfold r1 r2c kp)
        apply (unfold lcf)
        apply (cases "bstep s c"; cases "bstep t c")
           apply (simp_all add: kc e_def dflt_def oc on)
        done
    qed (rule tail; simp)+
    have "gpstep ?o (alp ?m k (s, t)) ?lc = Some \<lparr>l1 = dflt (al1 ?m k s) (gstep1 1 (al1 ?m k s) ?lc),
        l2 = dflt (al1 ?m k t) (if gkept ?o ?lc then gstep1 2 (al1 ?m k t) ?lc else None), leq = ?E\<rparr>"
      unfolding gpstep_def Let_def alp_def by (simp only: lp.select_convs fst_conv snd_conv)
    also have "\<dots> = Some (alp ?m k (?s', ?t'))"
      apply (unfold l1' l2' eqv)
      apply (unfold alp_def)
      apply (simp only: fst_conv snd_conv e_def)
      done
    finally have "gpstep ?o (alp ?m k (s, t)) ?lc = Some (alp ?m k (?s', ?t'))" .
    with mem show ?thesis by (auto simp: pn)
  qed
qed

section \<open>The theorems\<close>

lemma al1_init: "al1 m k binit = lempty" by (simp add: al1_def binit_def lempty_def aown_def)

lemma nview_al1: "ptrs s \<Longrightarrow> bnview s k = gnview (al1 m k s)"
proof -
  assume P: "ptrs s"
  show ?thesis
  proof (cases "bnmp s k")
    case None then show ?thesis by (simp add: bnview_def gnview_def)
  next
    case (Some f)
    with ptrs_D[OF P, of k] obtain i where f: "f = (k, i)" "i < 3" by (cases f) auto
    have r: "rrel k (bvio s k) = Some i \<longleftrightarrow> bvio s k = Some (k, i)"
      using ptrs_D[OF P, of k] f by (cases "bvio s k") (auto simp: rrel_def)
    show ?thesis using Some f by (simp add: bnview_def gnview_def Let_def iv_local[OF P] r lcont_nth)
  qed
qed

lemma reach_all:
  assumes lg: "\<And>p. p \<in> reach linit (gcmds (obsof u)) (gpstep (obsof u)) \<Longrightarrow> ggood (obsof u) p"
    and real: "\<forall>c \<in> set cs. breal c"
  shows "\<forall>k. alp (meof u) k (foldl (pnext bstep (bkept u)) (binit, binit) cs) \<in> reach linit (gcmds (obsof u)) (gpstep (obsof u))"
proof
  fix k
  let ?m = "meof u" and ?o = "obsof u"
  show "alp ?m k (foldl (pnext bstep (bkept u)) (binit, binit) cs) \<in> reach linit (gcmds ?o) (gpstep ?o)"
  proof (rule slot_local[where \<alpha> = "alp ?m" and nxt = "pnext bstep (bkept u)"
      and P = breal and initL = linit and LC = "gcmds ?o" and stepL = "gpstep ?o"])
    show "\<And>k. alp ?m k (binit, binit) = linit" by (simp add: alp_def al1_init linit_def)
    show "\<forall>c \<in> set cs. breal c" by (rule real)
  next
    fix bb c k
    assume "\<forall>j. alp ?m j bb \<in> reach linit (gcmds ?o) (gpstep ?o)" "breal c"
    then show "alp ?m k (pnext bstep (bkept u) bb c) = alp ?m k bb \<or>
        (\<exists>lc \<in> set (gcmds ?o). gpstep ?o (alp ?m k bb) lc = Some (alp ?m k (pnext bstep (bkept u) bb c)))"
      using sim[of u "fst bb" "snd bb" c k] lg by (cases bb) auto
  qed
qed

text \<open>The two lists the checker accepted for one slot (observer a group, C) give separation for
  every owner, every group's N and C, with any number of slots, owners and groups and any order
  of commands: nothing a group does reaches another group, without padding.\<close>
theorem sep_group_sound:
  assumes chk: "\<forall>obs \<in> {0, 2}. 0 < n \<and> (\<forall>i < n. ginv obs n i (ks obs))" and real: "\<forall>c \<in> set cs. breal c"
  shows "bview u (run binit bstep cs) = bview u (run binit bstep (purge bflows bactor u cs))"
proof -
  let ?m = "meof u" and ?o = "obsof u"
  have o3: "?o \<in> {0, 2}" by (cases u) simp_all
  have lg: "\<And>p. p \<in> reach linit (gcmds ?o) (gpstep ?o) \<Longrightarrow> ggood ?o p"
    using chk o3 ginv_sound by blast
  let ?b = "foldl (pnext bstep (bkept u)) (binit, binit) cs"
  have b: "?b = (run binit bstep cs, run binit bstep (purge bflows bactor u cs))"
    by (simp add: foldl_pnext purge_def)
  have "\<forall>k. alp ?m k ?b \<in> reach linit (gcmds ?o) (gpstep ?o)" by (rule reach_all[OF lg real])
  then have G: "\<forall>k. ggood ?o (alp ?m k (run binit bstep cs, run binit bstep (purge bflows bactor u cs)))"
    using lg b by simp
  let ?S = "run binit bstep cs" and ?T = "run binit bstep (purge bflows bactor u cs)"
  note F = good_facts[OF G]
  show ?thesis
  proof (cases u)
    case (BOwner o')
    show ?thesis
    proof (cases "bslot_of ?S o'")
      case None then show ?thesis using BOwner slot_eq[OF F(3)] by simp
    next
      case (Some k)
      have "bown ?S k = Some o'" by (rule slot_of_own[OF Some])
      with G BOwner have "lpodview (al1 (Some (grp o')) k ?S) = lpodview (al1 (Some (grp o')) k ?T)"
        by (auto simp: ggood_def alp_def aown_def)
      then show ?thesis using BOwner Some slot_eq[OF F(3)] podview_al1[OF F(1)] podview_al1[OF F(2)] by simp
    qed
  next
    case (BN g)
    have bt: "bnby ?T = bnby ?S" using F(3) by (simp add: bnby_def fun_eq_iff)
    have "\<And>k. bnby ?S g k \<Longrightarrow> gnview (al1 (Some g) k ?S) = gnview (al1 (Some g) k ?T)"
    proof -
      fix k assume "bnby ?S g k"
      then obtain o' where "bown ?S k = Some o'" "grp o' = g" by (auto simp: bnby_def split: option.splits)
      with G BN show "gnview (al1 (Some g) k ?S) = gnview (al1 (Some g) k ?T)"
        by (auto simp: ggood_def alp_def)
    qed
    then have "\<And>k. (if bnby ?S g k then bnview ?S k else None) = (if bnby ?T g k then bnview ?T k else None)"
      using bt nview_al1[OF F(1)] nview_al1[OF F(2)] by simp
    then show ?thesis using BN F(3) by (simp add: fun_eq_iff)
  next
    case BC
    then show ?thesis using F(3) by simp
  qed
qed

text \<open>P2 for any number of slots and groups: what the pod in slot k maps lies in its region, is
  allocated to slot k and mapped once; the slot's N mapping is only the virtio page of a live pod,
  and only the N of the owner's group may use it (bnby).\<close>
theorem struct_group:
  assumes chk: "0 < n" "\<forall>i < n. ginv 2 n i ks" and real: "\<forall>c \<in> set cs. breal c"
  defines "S \<equiv> run binit bstep cs"
  shows "inreg k (bbas S k) \<and> inreg k (bvio S k) \<and> inreg k (bgrw S k) \<and> inreg k (bmgr S k) \<and> inreg k (bnmp S k)
    \<and> (\<forall>f \<in> set (List.map_filter id [bbas S k, bvio S k, bmgr S k]). bfs S f = Suc k)
    \<and> distinct (List.map_filter id [bbas S k, bvio S k, bmgr S k])
    \<and> (bnmp S k \<noteq> None \<longrightarrow> bown S k \<noteq> None \<and> bnmp S k = bvio S k)"
proof -
  let ?b = "foldl (pnext bstep (bkept BC)) (binit, binit) cs"
  have lg: "\<And>p. p \<in> reach linit (gcmds (obsof BC)) (gpstep (obsof BC)) \<Longrightarrow> ggood (obsof BC) p"
    using chk ginv_sound by simp
  have "\<forall>j. alp (meof BC) j ?b \<in> reach linit (gcmds (obsof BC)) (gpstep (obsof BC))" by (rule reach_all[OF lg real])
  then have G: "\<forall>j. ggood 2 (alp None j ?b)" using lg by simp
  have b1: "fst ?b = S" by (simp add: foldl_pnext S_def)
  from G have W: "wfl (al1 None k S)" and L: "lstruct (al1 None k S)"
    by (simp_all add: ggood_def alp_def b1[symmetric])
  from W have r: "inreg k (bbas S k)" "inreg k (bvio S k)" "inreg k (bgrw S k)" "inreg k (bmgr S k)" "inreg k (bnmp S k)"
    by (auto simp: wfl_def intro!: inreg_rrel)
  let ?L = "List.map_filter id [bbas S k, bvio S k, bmgr S k]"
  have reg: "\<forall>f \<in> set ?L. fst f = k \<and> snd f < 3" using mf_reg[OF r(1) r(2) r(4)] by blast
  have ms: "lmapped (al1 None k S) = map snd ?L"
    unfolding lmapped_def using mf_snd[OF r(1) r(2) r(4)] by (simp del: map_filter_simps)
  have alloc: "\<forall>f \<in> set ?L. bfs S f = Suc k"
  proof
    fix f assume f: "f \<in> set ?L"
    with reg have fk: "f = (k, snd f)" "snd f < 3" by (cases f, auto)+
    from L ms f have "lfs (al1 None k S) ! snd f = 1" by (auto simp: lstruct_def)
    with fk show "bfs S f = Suc k" by (metis lfs_nth fsrel_1)
  qed
  have dist: "distinct ?L"
  proof -
    from L ms have "distinct (map snd ?L)" by (simp add: lstruct_def)
    moreover have "inj_on snd (set ?L)"
    proof (rule inj_onI)
      fix x y assume "x \<in> set ?L" "y \<in> set ?L" "snd x = snd y"
      with reg have "fst x = fst y" by metis
      with \<open>snd x = snd y\<close> show "x = y" by (simp add: prod_eq_iff)
    qed
    ultimately show ?thesis by (simp add: distinct_map)
  qed
  have nm: "bnmp S k \<noteq> None \<longrightarrow> bown S k \<noteq> None \<and> bnmp S k = bvio S k"
    using L rrel_inj[OF r(5) r(2)] by (auto simp: lstruct_def)
  show ?thesis using r alloc dist nm by blast
qed

end

end
