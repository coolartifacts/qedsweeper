(* The reductions of the VMID model, proven (continued from VmidSim.thy). A permutation of VMs 1..3
   and of the two CPUs (locale vperm) commutes with the real step (P_rstep); the 12 permutations of
   the reduced model are instances of it (permute_P). The relation Rr combines the renaming of
   generations, the values that are not read and the permutations. With Reduce.thy it gives
   vmid_real_sound: a list accepted for the reduced model proves ok in every reachable state of the
   real model, whose generations count up without bound. *)

theory VmidReduce
  imports Vmid_Proof1.VmidSim
begin

section \<open>Bits\<close>

lemma has_bit: "has m i = bit m i" by (simp add: has_def bit_iff_odd)

lemma has_add: "has (add m i) j \<longleftrightarrow> j = i \<or> has m j"
proof (cases "has m i")
  case True then show ?thesis by (auto simp: add_def)
next
  case False
  have "m + 2 ^ i = Bit_Operations.or m (2 ^ i)" by (rule disjunctive_add) (use False in \<open>auto simp: has_bit bit_exp_iff\<close>)
  then show ?thesis using False by (auto simp: add_def has_bit bit_or_iff bit_exp_iff)
qed

lemma has_zero [simp]: "\<not> has 0 j" by (simp add: has_def)

lemma has_lt: "m < 2 ^ N \<Longrightarrow> has m j \<Longrightarrow> j < N"
  by (metis bit_take_bit_iff has_bit take_bit_nat_eq_self_iff)

lemma bits_eq: "m < 2 ^ N \<Longrightarrow> n < 2 ^ N \<Longrightarrow> (\<And>j. j < N \<Longrightarrow> has m j = has n j) \<Longrightarrow> m = n"
  by (rule bit_eqI) (metis has_bit has_lt)

section \<open>Symmetry: VMs 1..3 and the CPUs in another order\<close>

text \<open>A permutation sg of the VMs that keeps VM 0 (VM 0 has two vCPUs, the others one), with inverse
  sgi, and a permutation pi of the CPUs with inverse pii. Thread u of VM v > 0 is thread v + 1.\<close>
locale vperm =
  fixes sg sgi pi pii :: "nat \<Rightarrow> nat"
  assumes sg0: "sg 0 = 0" and sg_lt: "v < 4 \<Longrightarrow> sg v < 4" and sgi_lt: "v < 4 \<Longrightarrow> sgi v < 4"
    and sgi_sg: "v < 4 \<Longrightarrow> sgi (sg v) = v" and sg_sgi: "v < 4 \<Longrightarrow> sg (sgi v) = v"
    and pi_lt: "c < 2 \<Longrightarrow> pi c < 2" and pii_lt: "c < 2 \<Longrightarrow> pii c < 2"
    and pii_pi: "c < 2 \<Longrightarrow> pii (pi c) = c" and pi_pii: "c < 2 \<Longrightarrow> pi (pii c) = c"
begin

definition tau :: "nat \<Rightarrow> nat" where "tau u = (if u < 2 then u else sg (u - 1) + 1)"
definition taui :: "nat \<Rightarrow> nat" where "taui u = (if u < 2 then u else sgi (u - 1) + 1)"

definition ptlb :: "nat \<Rightarrow> nat" where
  "ptlb m = foldl (\<lambda>a (i, v). if has m (tbit i v) then add a (tbit i (sg v)) else a) 0 (List.product [0..<NIDX] [0..<NVM])"
definition pmask :: "nat \<Rightarrow> nat" where
  "pmask m = foldl (\<lambda>a k. if has m k then add a (pi k) else a) 0 [0..<NCPU]"
definition pth :: "thr_r \<Rightarrow> thr_r" where
  "pth x = x\<lparr>cpu := map_option pi (cpu x), tpc := (case tpc x of RollFlush m \<Rightarrow> RollFlush (pmask m) | q \<Rightarrow> q)\<rparr>"

definition P :: "state \<Rightarrow> state" where
  "P s = s\<lparr>ids := map (\<lambda>w. ids s ! sgi w) [0..<NVM], active := map (\<lambda>c. active s ! pii c) [0..<NCPU],
     reserved := map (\<lambda>c. reserved s ! pii c) [0..<NCPU], vttbr := map (\<lambda>c. vttbr s ! pii c) [0..<NCPU],
     tlb := map (\<lambda>c. ptlb (tlb s ! pii c)) [0..<NCPU], thr := map (\<lambda>u. pth (thr s ! taui u)) [0..<NT]\<rparr>"

lemma sg_pos: assumes "0 < v" "v < 4" shows "0 < sg v"
proof (rule ccontr)
  assume "\<not> 0 < sg v" then have "sg v = 0" by simp
  then have "sgi (sg v) = sgi (sg 0)" by (simp add: sg0)
  then show False using sgi_sg[of v] sgi_sg[of 0] assms by simp
qed
lemma sgi_pos: assumes "0 < v" "v < 4" shows "0 < sgi v"
proof (rule ccontr)
  assume "\<not> 0 < sgi v" then have "sgi v = 0" by simp
  then have "sg (sgi v) = 0" by (simp add: sg0)
  then show False using sg_sgi[of v] assms by simp
qed
lemma tau_lt: "u < 5 \<Longrightarrow> tau u < 5" using sg_lt[of "u - 1"] by (simp add: tau_def)
lemma taui_lt: "u < 5 \<Longrightarrow> taui u < 5" using sgi_lt[of "u - 1"] by (simp add: taui_def)
lemma taui_tau: "u < 5 \<Longrightarrow> taui (tau u) = u" using sgi_sg[of "u - 1"] sg_pos[of "u - 1"] by (simp add: tau_def taui_def)
lemma tau_taui: "u < 5 \<Longrightarrow> tau (taui u) = u" using sg_sgi[of "u - 1"] sgi_pos[of "u - 1"] by (simp add: tau_def taui_def)
lemma tau_inj: assumes "u < 5" "u' < 5" shows "tau u = tau u' \<longleftrightarrow> u = u'"
proof
  assume "tau u = tau u'" then have "taui (tau u) = taui (tau u')" by simp
  then show "u = u'" using taui_tau[OF assms(1)] taui_tau[OF assms(2)] by simp
qed simp
lemma sg_inj: assumes "v < 4" "v' < 4" shows "sg v = sg v' \<longleftrightarrow> v = v'"
proof
  assume "sg v = sg v'" then have "sgi (sg v) = sgi (sg v')" by simp
  then show "v = v'" using sgi_sg[OF assms(1)] sgi_sg[OF assms(2)] by simp
qed simp
lemma pi_inj: assumes "c < 2" "c' < 2" shows "pi c = pi c' \<longleftrightarrow> c = c'"
proof
  assume "pi c = pi c'" then have "pii (pi c) = pii (pi c')" by simp
  then show "c = c'" using pii_pi[OF assms(1)] pii_pi[OF assms(2)] by simp
qed simp

lemma l4: "w < 4 \<Longrightarrow> [0::nat, 1, 2, 3] ! w = w"
proof -
  assume "w < 4" then have "w = 0 \<or> w = 1 \<or> w = 2 \<or> w = 3" by presburger
  then show ?thesis by auto
qed

lemma vm_tau: "u < 5 \<Longrightarrow> vm_of (tau u) = sg (vm_of u)"
  using sg0 sg_lt[of 1] sg_lt[of 2] sg_lt[of 3] l4 by (drule_tac t5) (auto simp: tau_def vm_of_def VCPU_VM_def)

lemma P_simps [simp]:
  "gen (P s) = gen s" "bitmap (P s) = bitmap s" "cur_idx (P s) = cur_idx s" "locked (P s) = locked s"
  "zero_flag (P s) = zero_flag s" "stale (P s) = stale s" "shared (P s) = shared s"
  "length (ids (P s)) = 4" "length (active (P s)) = 2" "length (reserved (P s)) = 2" "length (vttbr (P s)) = 2"
  "length (tlb (P s)) = 2" "length (thr (P s)) = 5"
  by (simp_all add: P_def NVM_def NCPU_def NT_def)

lemma P_nth:
  "v < 4 \<Longrightarrow> ids (P s) ! sg v = ids s ! v" "c < 2 \<Longrightarrow> active (P s) ! pi c = active s ! c"
  "c < 2 \<Longrightarrow> reserved (P s) ! pi c = reserved s ! c" "c < 2 \<Longrightarrow> vttbr (P s) ! pi c = vttbr s ! c"
  "c < 2 \<Longrightarrow> tlb (P s) ! pi c = ptlb (tlb s ! c)" "u < 5 \<Longrightarrow> thr (P s) ! tau u = pth (thr s ! u)"
  using sg_lt sgi_sg pi_lt pii_pi tau_lt taui_tau by (simp_all add: P_def NVM_def NCPU_def NT_def)

lemma P_nth':
  "w < 4 \<Longrightarrow> ids (P s) ! w = ids s ! sgi w" "c < 2 \<Longrightarrow> active (P s) ! c = active s ! pii c"
  "c < 2 \<Longrightarrow> reserved (P s) ! c = reserved s ! pii c" "c < 2 \<Longrightarrow> vttbr (P s) ! c = vttbr s ! pii c"
  "c < 2 \<Longrightarrow> tlb (P s) ! c = ptlb (tlb s ! pii c)" "u < 5 \<Longrightarrow> thr (P s) ! u = pth (thr s ! taui u)"
  by (simp_all add: P_def NVM_def NCPU_def NT_def)

end


context vperm
begin

lemma tbit_inj: "v < 4 \<Longrightarrow> v' < 4 \<Longrightarrow> tbit i v = tbit i' v' \<longleftrightarrow> i = i' \<and> v = v'"
  by (simp add: tbit_def NVM_def) presburger

lemma has_ptlb_fold:
  "has (foldl (\<lambda>a (i, v). if has m (tbit i v) then add a (tbit i (sg v)) else a) a0 L) j
     \<longleftrightarrow> has a0 j \<or> (\<exists>(i, v) \<in> set L. has m (tbit i v) \<and> j = tbit i (sg v))"
proof (induction L arbitrary: a0)
  case (Cons iv L)
  obtain i v where iv: "iv = (i, v)" by (cases iv)
  show ?case unfolding iv foldl_Cons Cons.IH by (auto simp: has_add)
qed simp

lemma has_ptlb: "has (ptlb m) j \<longleftrightarrow> (\<exists>i < 4. \<exists>v < 4. has m (tbit i v) \<and> j = tbit i (sg v))"
  unfolding ptlb_def has_ptlb_fold NIDX_def NVM_def by force

lemma ptlb_fold_lt:
  "a0 < 2 ^ 16 \<Longrightarrow> set L \<subseteq> {..<4} \<times> {..<4} \<Longrightarrow>
     foldl (\<lambda>a (i, v). if has m (tbit i v) then add a (tbit i (sg v)) else a) a0 L < 2 ^ 16"
proof (induction L arbitrary: a0)
  case (Cons iv L)
  obtain i v where iv: "iv = (i, v)" by (cases iv)
  have "tbit i (sg v) < 16" using Cons(3) iv sg_lt[of v] by (simp add: tbit_lt NIDX_def NVM_def)
  then have "add a0 (tbit i (sg v)) < 2 ^ 16" using Cons(2) by (rule add_lt[rotated])
  then show ?case using Cons iv by simp
qed simp

lemma ptlb_lt: "ptlb m < 2 ^ 16"
  unfolding ptlb_def by (rule ptlb_fold_lt) (auto simp: NIDX_def NVM_def)

lemma ptlb_lt' [simp]: "ptlb m < 65536" using ptlb_lt by simp

lemma ptlb0 [simp]: "ptlb 0 = 0"
  by (rule bits_eq[of _ 16]) (simp_all add: has_ptlb ptlb_lt)

lemma tbit_sg_eq: "v < 4 \<Longrightarrow> v' < 4 \<Longrightarrow> tbit i (sg v) = tbit i' (sg v') \<longleftrightarrow> i = i' \<and> v = v'"
  using tbit_inj[OF sg_lt sg_lt] sg_inj by simp

lemma has_ptlb_tbit: assumes i: "i < 4" and v: "v < 4" shows "has (ptlb m) (tbit i (sg v)) \<longleftrightarrow> has m (tbit i v)"
proof
  assume "has (ptlb m) (tbit i (sg v))"
  then obtain i' v' where "v' < 4" "has m (tbit i' v')" "tbit i (sg v) = tbit i' (sg v')" unfolding has_ptlb by blast
  then show "has m (tbit i v)" using tbit_sg_eq[OF v] by simp
next
  assume "has m (tbit i v)" then show "has (ptlb m) (tbit i (sg v))" unfolding has_ptlb using i v by blast
qed

lemma ptlb_add:
  assumes "m < 2 ^ 16" "i < 4" "v < 4" shows "ptlb (add m (tbit i v)) = add (ptlb m) (tbit i (sg v))"
proof (rule bits_eq[of _ 16])
  show "add (ptlb m) (tbit i (sg v)) < 2 ^ 16" using ptlb_lt assms sg_lt[of v] by (intro add_lt) (auto simp: tbit_lt NIDX_def NVM_def)
  fix j show "has (ptlb (add m (tbit i v))) j = has (add (ptlb m) (tbit i (sg v))) j"
    unfolding has_ptlb has_add
  proof
    assume "\<exists>i' < 4. \<exists>v' < 4. (tbit i' v' = tbit i v \<or> has m (tbit i' v')) \<and> j = tbit i' (sg v')"
    then obtain i' v' where a: "i' < 4" "v' < 4" "tbit i' v' = tbit i v \<or> has m (tbit i' v')" "j = tbit i' (sg v')" by blast
    show "j = tbit i (sg v) \<or> (\<exists>i' < 4. \<exists>v' < 4. has m (tbit i' v') \<and> j = tbit i' (sg v'))"
    proof (cases "tbit i' v' = tbit i v")
      case True then have "i' = i" "v' = v" using tbit_inj[OF a(2) assms(3)] by simp_all
      then show ?thesis using a by simp
    next
      case False then show ?thesis using a by blast
    qed
  next
    assume "j = tbit i (sg v) \<or> (\<exists>i' < 4. \<exists>v' < 4. has m (tbit i' v') \<and> j = tbit i' (sg v'))"
    then show "\<exists>i' < 4. \<exists>v' < 4. (tbit i' v' = tbit i v \<or> has m (tbit i' v')) \<and> j = tbit i' (sg v')"
      using assms(2,3) by blast
  qed
qed (rule ptlb_lt)

lemma has_pmask_fold:
  "has (foldl (\<lambda>a k. if has m k then add a (pi k) else a) a0 L) j \<longleftrightarrow> has a0 j \<or> (\<exists>k \<in> set L. has m k \<and> j = pi k)"
  by (induction L arbitrary: a0) (auto simp: has_add)

lemma has_pmask: "has (pmask m) j \<longleftrightarrow> (\<exists>k < 2. has m k \<and> j = pi k)"
  by (auto simp: pmask_def has_pmask_fold NCPU_def)

lemma pmask_fold_lt: "a0 < 4 \<Longrightarrow> set L \<subseteq> {..<2} \<Longrightarrow> foldl (\<lambda>a k. if has m k then add a (pi k) else a) a0 L < 4"
proof (induction L arbitrary: a0)
  case (Cons k L)
  have "add a0 (pi k) < 2 ^ 2" using Cons(2,3) pi_lt[of k] by (intro add_lt) auto
  then show ?case using Cons by simp
qed simp

lemma pmask_lt: "pmask m < 4" unfolding pmask_def by (rule pmask_fold_lt) (auto simp: NCPU_def)

lemma pmask0 [simp]: "pmask 0 = 0" by (rule bits_eq[of _ 2]) (simp_all add: has_pmask pmask_lt)

lemma has_pmask_pi: "k < 2 \<Longrightarrow> has (pmask m) (pi k) \<longleftrightarrow> has m k"
  unfolding has_pmask using pi_lt by (auto simp: pi_inj)

lemma pmask_add: "m < 4 \<Longrightarrow> k < 2 \<Longrightarrow> pmask (add m k) = add (pmask m) (pi k)"
proof (rule bits_eq[of _ 2])
  assume "m < 4" "k < 2"
  then show "add (pmask m) (pi k) < 2 ^ 2" using pmask_lt pi_lt[of k] by (intro add_lt) auto
  fix j show "has (pmask (add m k)) j = has (add (pmask m) (pi k)) j"
    unfolding has_pmask has_add using \<open>k < 2\<close> pi_lt by (auto simp: pi_inj)
qed (use pmask_lt in simp)

lemma pmask3: "m < 4 \<Longrightarrow> pmask m = 3 \<longleftrightarrow> m = 3"
proof -
  assume m: "m < 4"
  have h3: "has 3 j \<longleftrightarrow> j < 2" for j
  proof (cases "j < 2")
    case True then have "j = 0 \<or> j = 1" by auto
    then show ?thesis by (auto simp: has_def)
  next
    case False
    have "(2::nat) ^ 2 \<le> 2 ^ j" using False by (intro power_increasing) auto
    then have "(3::nat) div 2 ^ j = 0" by (intro div_less) simp
    then show ?thesis using False by (simp add: has_def)
  qed
  have "pmask m = 3 \<longleftrightarrow> (\<forall>j < 2. has (pmask m) j)"
  proof
    assume "\<forall>j < 2. has (pmask m) j"
    then show "pmask m = 3" by (intro bits_eq[of _ 2]) (use pmask_lt h3 in auto)
  qed (simp add: h3)
  also have "\<dots> \<longleftrightarrow> (\<forall>k < 2. has m k)"
  proof
    assume h: "\<forall>j < 2. has (pmask m) j"
    show "\<forall>k < 2. has m k"
    proof (intro allI impI)
      fix k :: nat assume k: "k < 2"
      then show "has m k" using h pi_lt[OF k] has_pmask_pi[OF k, of m] by simp
    qed
  next
    assume h: "\<forall>k < 2. has m k"
    show "\<forall>j < 2. has (pmask m) j"
    proof (intro allI impI)
      fix j :: nat assume j: "j < 2"
      then show "has (pmask m) j" using h pii_lt[OF j] has_pmask_pi[OF pii_lt[OF j], of m] pi_pii[OF j] by simp
    qed
  qed
  also have "\<dots> \<longleftrightarrow> m = 3"
  proof
    assume "\<forall>k < 2. has m k"
    then show "m = 3" by (intro bits_eq[of _ 2]) (use m h3 in auto)
  qed (simp add: h3)
  finally show ?thesis .
qed

definition ppc :: "pc \<Rightarrow> pc" where "ppc p = (case p of RollFlush m \<Rightarrow> RollFlush (pmask m) | q \<Rightarrow> q)"

lemma pth_simps [simp]: "cpu (pth x) = map_option pi (cpu x)" "tpc (pth x) = ppc (tpc x)" "tv (pth x) = tv x"
  "told (pth x) = told x" "updated (pth x) = updated x"
  by (simp_all add: pth_def ppc_def)

lemma pth_upd [simp]: "pth (x\<lparr>tpc := p\<rparr>) = (pth x)\<lparr>tpc := ppc p\<rparr>" "pth (x\<lparr>cpu := c\<rparr>) = (pth x)\<lparr>cpu := map_option pi c\<rparr>"
  "pth (x\<lparr>tv := v\<rparr>) = (pth x)\<lparr>tv := v\<rparr>" "pth (x\<lparr>told := v\<rparr>) = (pth x)\<lparr>told := v\<rparr>"
  "pth (x\<lparr>updated := b\<rparr>) = (pth x)\<lparr>updated := b\<rparr>"
  by (simp_all add: pth_def ppc_def)

lemma pth_thr0 [simp]: "pth thr0 = thr0" by (simp add: pth_def thr0_def)

lemma ppc_simps [simp]: "ppc Off = Off" "ppc Loaded = Loaded" "ppc ReadId = ReadId" "ppc ReadActive = ReadActive"
  "ppc Check = Check" "ppc Cmpxchg = Cmpxchg" "ppc Lock = Lock" "ppc Reread = Reread" "ppc NewVmid = NewVmid"
  "ppc RollGen = RollGen" "ppc (RollFlush m) = RollFlush (pmask m)" "ppc RollTlbi = RollTlbi" "ppc SetActive = SetActive"
  "ppc LoadVttbr = LoadVttbr" "ppc Guest = Guest"
  by (simp_all add: ppc_def)

lemma ppc_eq: "(ppc p = q) = (case q of RollFlush m' \<Rightarrow> (\<exists>m. p = RollFlush m \<and> pmask m = m') | _ \<Rightarrow> p = q)"
  by (cases p; cases q) (auto simp: ppc_def)

end


lemma map_perm_upd:
  assumes "length xs = n" "t < n" "g t < n" "\<And>u. u < n \<Longrightarrow> f u < n" "\<And>u. u < n \<Longrightarrow> f u = t \<longleftrightarrow> u = g t"
  shows "map (\<lambda>u. h (xs[t := y] ! f u)) [0..<n] = (map (\<lambda>u. h (xs ! f u)) [0..<n])[g t := h y]"
  apply (rule nth_equalityI)
   apply (simp add: assms(1))
  subgoal for i using assms(1-4) assms(5)[of i] assms(5)[of "g t"] by (cases "i = g t") (auto simp: nth_list_update)
  done

lemma set_perm:
  assumes "length xs = n" "\<And>w. w < n \<Longrightarrow> f w < n" "\<And>v. v < n \<Longrightarrow> \<exists>w < n. f w = v"
  shows "set (map (\<lambda>w. xs ! f w) [0..<n]) = set xs"
proof
  show "set (map (\<lambda>w. xs ! f w) [0..<n]) \<subseteq> set xs" using assms(1,2) by auto
  show "set xs \<subseteq> set (map (\<lambda>w. xs ! f w) [0..<n])"
  proof
    fix x assume "x \<in> set xs"
    then obtain v where v: "v < n" "xs ! v = x" using assms(1) by (auto simp: in_set_conv_nth)
    then obtain w where "w < n" "f w = v" using assms(3) by blast
    then show "x \<in> set (map (\<lambda>w. xs ! f w) [0..<n])" using v by force
  qed
qed

context vperm
begin

lemma sgi_eq: "w < 4 \<Longrightarrow> v < 4 \<Longrightarrow> sgi w = v \<longleftrightarrow> w = sg v" using sg_sgi sgi_sg by auto
lemma pii_eq: "c < 2 \<Longrightarrow> k < 2 \<Longrightarrow> pii c = k \<longleftrightarrow> c = pi k" using pi_pii pii_pi by auto
lemma taui_eq: "u < 5 \<Longrightarrow> t < 5 \<Longrightarrow> taui u = t \<longleftrightarrow> u = tau t" using tau_taui taui_tau by auto

lemma P_upd:
  assumes w: "wf s"
  shows "t < 5 \<Longrightarrow> P (set_thr s t x) = set_thr (P s) (tau t) (pth x)"
    "v < 4 \<Longrightarrow> P (s\<lparr>ids := (ids s)[v := y]\<rparr>) = (P s)\<lparr>ids := (ids (P s))[sg v := y]\<rparr>"
    "k < 2 \<Longrightarrow> P (s\<lparr>active := (active s)[k := y]\<rparr>) = (P s)\<lparr>active := (active (P s))[pi k := y]\<rparr>"
    "k < 2 \<Longrightarrow> P (s\<lparr>reserved := (reserved s)[k := y]\<rparr>) = (P s)\<lparr>reserved := (reserved (P s))[pi k := y]\<rparr>"
    "k < 2 \<Longrightarrow> P (s\<lparr>vttbr := (vttbr s)[k := y]\<rparr>) = (P s)\<lparr>vttbr := (vttbr (P s))[pi k := y]\<rparr>"
    "k < 2 \<Longrightarrow> P (s\<lparr>tlb := (tlb s)[k := m]\<rparr>) = (P s)\<lparr>tlb := (tlb (P s))[pi k := ptlb m]\<rparr>"
proof -
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    "length (tlb s) = 2" "length (thr s) = 5" using w by (simp_all add: wf_def)
  show "t < 5 \<Longrightarrow> P (set_thr s t x) = set_thr (P s) (tau t) (pth x)"
    unfolding P_def set_thr_def NT_def using map_perm_upd[of "thr s" 5 t tau taui pth x] l tau_lt taui_lt taui_eq by simp
  show "v < 4 \<Longrightarrow> P (s\<lparr>ids := (ids s)[v := y]\<rparr>) = (P s)\<lparr>ids := (ids (P s))[sg v := y]\<rparr>"
    unfolding P_def NVM_def using map_perm_upd[of "ids s" 4 v sg sgi id y] l sg_lt sgi_lt sgi_eq by simp
  show "k < 2 \<Longrightarrow> P (s\<lparr>active := (active s)[k := y]\<rparr>) = (P s)\<lparr>active := (active (P s))[pi k := y]\<rparr>"
    unfolding P_def NCPU_def using map_perm_upd[of "active s" 2 k pi pii id y] l pi_lt pii_lt pii_eq by simp
  show "k < 2 \<Longrightarrow> P (s\<lparr>reserved := (reserved s)[k := y]\<rparr>) = (P s)\<lparr>reserved := (reserved (P s))[pi k := y]\<rparr>"
    unfolding P_def NCPU_def using map_perm_upd[of "reserved s" 2 k pi pii id y] l pi_lt pii_lt pii_eq by simp
  show "k < 2 \<Longrightarrow> P (s\<lparr>vttbr := (vttbr s)[k := y]\<rparr>) = (P s)\<lparr>vttbr := (vttbr (P s))[pi k := y]\<rparr>"
    unfolding P_def NCPU_def using map_perm_upd[of "vttbr s" 2 k pi pii id y] l pi_lt pii_lt pii_eq by simp
  show "k < 2 \<Longrightarrow> P (s\<lparr>tlb := (tlb s)[k := m]\<rparr>) = (P s)\<lparr>tlb := (tlb (P s))[pi k := ptlb m]\<rparr>"
    unfolding P_def NCPU_def using map_perm_upd[of "tlb s" 2 k pi pii ptlb m] l pi_lt pii_lt pii_eq by simp
qed

lemma P_fields [simp]:
  "P (s\<lparr>gen := g\<rparr>) = (P s)\<lparr>gen := g\<rparr>" "P (s\<lparr>bitmap := b\<rparr>) = (P s)\<lparr>bitmap := b\<rparr>"
  "P (s\<lparr>cur_idx := i\<rparr>) = (P s)\<lparr>cur_idx := i\<rparr>" "P (s\<lparr>locked := l\<rparr>) = (P s)\<lparr>locked := l\<rparr>"
  "P (s\<lparr>zero_flag := z\<rparr>) = (P s)\<lparr>zero_flag := z\<rparr>" "P (s\<lparr>stale := z\<rparr>) = (P s)\<lparr>stale := z\<rparr>"
  "P (s\<lparr>shared := z\<rparr>) = (P s)\<lparr>shared := z\<rparr>"
  by (simp_all add: P_def)

lemma P_tlb0: "P (s\<lparr>tlb := replicate NCPU 0\<rparr>) = (P s)\<lparr>tlb := replicate NCPU 0\<rparr>"
proof -
  have "map (\<lambda>c. ptlb (replicate 2 0 ! pii c)) [0..<2] = replicate 2 (0::nat)"
    by (rule nth_equalityI) (simp_all add: pii_lt)
  then show ?thesis by (cases s) (simp add: P_def NCPU_def)
qed

lemma P_resmap: "wf s \<Longrightarrow> P (s\<lparr>reserved := map f (reserved s)\<rparr>) = (P s)\<lparr>reserved := map f (reserved (P s))\<rparr>"
  using pii_lt by (simp add: P_def NCPU_def wf_def)

lemma P_set_pc: "wf s \<Longrightarrow> t < 5 \<Longrightarrow> P (set_pc s t p) = set_pc (P s) (tau t) (ppc p)"
  using P_upd(1)[of s t] P_nth(6)[of t s] by (simp add: set_pc_def)

lemma surj_taui: "v < 5 \<Longrightarrow> \<exists>u < 5. taui u = v" using tau_lt[of v] taui_tau[of v] by blast
lemma surj_sgi: "v < 4 \<Longrightarrow> \<exists>u < 4. sgi u = v" using sg_lt[of v] sgi_sg[of v] by blast
lemma surj_pii: "v < 2 \<Longrightarrow> \<exists>u < 2. pii u = v" using pi_lt[of v] pii_pi[of v] by blast

lemma thr_P_set: "wf s \<Longrightarrow> set (thr (P s)) = pth ` set (thr s)"
proof -
  assume w: "wf s"
  have "set (map (\<lambda>u. thr s ! taui u) [0..<5]) = set (thr s)"
    by (rule set_perm) (use w taui_lt surj_taui in \<open>auto simp: wf_def\<close>)
  then show ?thesis by (simp add: P_def NT_def image_set[symmetric] del: image_set) (metis image_image list.set_map)
qed

lemma wf_P: "wf s \<Longrightarrow> wf (P s)"
  using pi_lt by (auto simp: wf_def thr_P_set)

lemma vms_P: "wf s \<Longrightarrow> vms (P s) = vms s"
proof -
  assume w: "wf s"
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    using w by (simp_all add: wf_def)
  have "set (ids (P s)) = set (map (\<lambda>w. ids s ! sgi w) [0..<4])" by (simp add: P_def NVM_def del: set_map)
  also have "\<dots> = set (ids s)" by (rule set_perm) (use l sgi_lt surj_sgi in auto)
  finally have a: "set (ids (P s)) = set (ids s)" .
  have "set (active (P s)) = set (map (\<lambda>c. active s ! pii c) [0..<2])" by (simp add: P_def NCPU_def del: set_map)
  also have "\<dots> = set (active s)" by (rule set_perm) (use l pii_lt surj_pii in auto)
  finally have b: "set (active (P s)) = set (active s)" .
  have "set (reserved (P s)) = set (map (\<lambda>c. reserved s ! pii c) [0..<2])" by (simp add: P_def NCPU_def del: set_map)
  also have "\<dots> = set (reserved s)" by (rule set_perm) (use l pii_lt surj_pii in auto)
  finally have c: "set (reserved (P s)) = set (reserved s)" .
  have "set (vttbr (P s)) = set (map (\<lambda>c. vttbr s ! pii c) [0..<2])" by (simp add: P_def NCPU_def del: set_map)
  also have "\<dots> = set (vttbr s)" by (rule set_perm) (use l pii_lt surj_pii in auto)
  finally have d: "set (vttbr (P s)) = set (vttbr s)" .
  show ?thesis using a b c d w by (simp add: vms_def thr_P_set image_image)
qed

lemma labels_P: "wf s \<Longrightarrow> labels (P s) = labels s" by (simp add: labels_def vms_P)

lemma ppc_in: "ppc p \<in> A \<longleftrightarrow> p \<in> A" if "\<forall>m. RollFlush m \<notin> A" for A
  using that by (cases p) (auto simp: ppc_def)

lemma tok_P: "tok x \<Longrightarrow> tok (pth x)"
proof -
  assume t: "tok x"
  have "tpc x = RollFlush m \<Longrightarrow> pmask m < 3" for m
    using t pmask_lt[of m] pmask3[of m] by (auto simp: tok_def)
  then show ?thesis using t by (cases "tpc x") (auto simp: tok_def ppc_def)
qed

lemma inv_r_P: "inv_r s \<Longrightarrow> inv_r (P s)"
proof -
  assume i: "inv_r s"
  have w: "wf s" using i by (simp add: inv_r_def)
  have "set (tlb (P s)) \<subseteq> {..<2 ^ 16}" unfolding P_def using ptlb_lt by auto
  then show ?thesis using i w wf_P[OF w] vms_P[OF w] tok_P by (auto simp: inv_r_def thr_P_set)
qed

lemma ok_alt: "ok s \<longleftrightarrow> \<not> zero_flag s \<and> \<not> stale s \<and> \<not> shared s \<and>
     (\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"
proof -
  have "(\<forall>a \<in> set [0..<4]. \<forall>b \<in> set [0..<a]. \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))
      \<longleftrightarrow> (\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"
  proof
    assume h: "\<forall>a \<in> set [0..<4]. \<forall>b \<in> set [0..<a]. \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    show "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    proof (intro allI impI)
      fix a b :: nat assume a: "a < 4" and b: "b < 4" and ab: "a \<noteq> b"
      show "\<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
      proof (cases "b < a")
        case True then show ?thesis using h a by simp
      next
        case False then have "a < b" using ab by simp
        then have "\<not> (ids s ! b = ids s ! a \<and> vg (ids s ! b) = gen s)" using h b by simp
        then show ?thesis by auto
      qed
    qed
  qed auto
  then show ?thesis unfolding ok_def NVM_def by simp
qed

lemma ok_P: "wf s \<Longrightarrow> ok (P s) \<longleftrightarrow> ok s"
proof -
  assume w: "wf s"
  have "(\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids (P s) ! a = ids (P s) ! b \<and> vg (ids (P s) ! a) = gen s))
      \<longleftrightarrow> (\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"
  proof
    assume h: "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids (P s) ! a = ids (P s) ! b \<and> vg (ids (P s) ! a) = gen s)"
    show "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    proof (intro allI impI)
      fix a b :: nat assume a: "a < 4" and b: "b < 4" and ab: "a \<noteq> b"
      have "sg a \<noteq> sg b" using sg_inj[OF a b] ab by simp
      then show "\<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
        using h sg_lt[OF a] sg_lt[OF b] P_nth(1)[OF a, of s] P_nth(1)[OF b, of s] by metis
    qed
  next
    assume h: "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    show "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids (P s) ! a = ids (P s) ! b \<and> vg (ids (P s) ! a) = gen s)"
    proof (intro allI impI)
      fix a b :: nat assume a: "a < 4" and b: "b < 4" and ab: "a \<noteq> b"
      have "sgi a \<noteq> sgi b" using ab sg_sgi[OF a] sg_sgi[OF b] by metis
      then show "\<not> (ids (P s) ! a = ids (P s) ! b \<and> vg (ids (P s) ! a) = gen s)"
        using h sgi_lt[OF a] sgi_lt[OF b] P_nth'(1)[OF a, of s] P_nth'(1)[OF b, of s] by metis
    qed
  qed
  then show ?thesis unfolding ok_alt by simp
qed

lemma rename_P: "wf s \<Longrightarrow> rename f (P s) = P (rename f s)"
  using sgi_lt pii_lt taui_lt by (simp add: rename_def P_def wf_def NVM_def NCPU_def NT_def rth_def pth_def)

end

context vperm
begin

lemma cpu_P_iff: "wf s \<Longrightarrow> c < 2 \<Longrightarrow> (\<exists>x \<in> set (thr (P s)). cpu x = Some c) \<longleftrightarrow> (\<exists>x \<in> set (thr s). cpu x = Some (pii c))"
proof -
  assume w: "wf s" and c: "c < 2"
  have "cpu x = Some k \<Longrightarrow> x \<in> set (thr s) \<Longrightarrow> k < 2" for x k using w by (auto simp: wf_def)
  then show ?thesis unfolding thr_P_set[OF w] using c pi_pii pii_pi by (auto simp: image_iff) (metis pi_pii)
qed

end

definition dth :: "thr_r \<Rightarrow> thr_r" where
  "dth x = x\<lparr>tv := (if tpc x \<in> {ReadActive, Check, Cmpxchg, SetActive} then tv x else ZERO),
       told := (if tpc x \<in> {Check, Cmpxchg} then told x else ZERO),
       updated := (if (case tpc x of RollFlush _ \<Rightarrow> True | p \<Rightarrow> p \<in> {NewVmid, RollGen, RollTlbi, SetActive, LoadVttbr})
                   then updated x else False)\<rparr>"

lemma dead_dth: "dead s = s\<lparr>thr := map dth (thr s),
    vttbr := map (\<lambda>c. if (\<exists>x \<in> set (thr s). cpu x = Some c) then vttbr s ! c else ZERO) [0..<NCPU]\<rparr>"
  by (simp add: dead_def dth_def Let_def)

context vperm
begin

lemma dth_pth: "dth (pth x) = pth (dth x)"
  by (cases "tpc x") (simp_all add: dth_def pth_def ppc_def)

lemma dead_P:
  assumes w: "wf s" shows "dead (P s) = P (dead s)"
proof -
  have l: "length (thr s) = 5" "length (vttbr s) = 2" using w by (simp_all add: wf_def)
  have t: "map dth (thr (P s)) = thr (P (dead s))"
    using taui_lt l by (simp add: P_def dead_dth NT_def dth_pth)
  have v: "map (\<lambda>c. if (\<exists>x \<in> set (thr (P s)). cpu x = Some c) then vttbr (P s) ! c else ZERO) [0..<NCPU] = vttbr (P (dead s))"
  proof (rule nth_equalityI)
    fix c assume "c < length (map (\<lambda>c. if (\<exists>x \<in> set (thr (P s)). cpu x = Some c) then vttbr (P s) ! c else ZERO) [0..<NCPU])"
    then have c: "c < 2" by (simp add: NCPU_def)
    show "map (\<lambda>c. if (\<exists>x \<in> set (thr (P s)). cpu x = Some c) then vttbr (P s) ! c else ZERO) [0..<NCPU] ! c = vttbr (P (dead s)) ! c"
      using c cpu_P_iff[OF w c] pii_lt[OF c] P_nth'(4)[OF c, of s] P_nth'(4)[OF c, of "dead s"]
      by (simp add: dead_dth NCPU_def)
  qed (simp add: P_def NCPU_def)
  show ?thesis unfolding dead_dth[of "P s"] t v by (simp add: P_def dead_dth)
qed

lemma reord_tlb: "r\<lparr>zero_flag := a, stale := b, tlb := x\<rparr> = r\<lparr>tlb := x\<rparr>\<lparr>zero_flag := a, stale := b\<rparr>" for r :: state
  by (cases r) simp

lemma run_guest_P:
  assumes i: "inv_r s" and t: "t < 5" and k: "cpu (thr s ! t) = Some k"
  shows "P (run_guest s t) = run_guest (P s) (tau t)"
proof -
  have w: "wf s" using i by (simp add: inv_r_def)
  have l: "length (thr s) = 5" "length (vttbr s) = 2" "length (tlb s) = 2" using w by (simp_all add: wf_def)
  have kl: "k < 2" using w k t l by (auto simp: wf_def)
  have ck: "cpu (thr (P s) ! tau t) = Some (pi k)" using P_nth(6)[OF t] k by simp
  have vk: "vttbr (P s) ! pi k = vttbr s ! k" "tlb (P s) ! pi k = ptlb (tlb s ! k)" using P_nth(4,5)[OF kl] by simp_all
  define i0 where "i0 = vi (vttbr s ! k)"
  have i4: "i0 < 4" using i kl l unfolding i0_def by (auto simp: inv_r_def vms_def vok_def NIDX_def)
  have m: "tlb s ! k < 2 ^ 16" using i kl l by (simp add: inv_r_def)
  have vm: "vm_of t < 4" "vm_of (tau t) = sg (vm_of t)" using vm_of_lt[OF t] vm_tau[OF t] by simp_all
  have st: "(\<exists>b \<in> set [0..<NVM]. b \<noteq> sg (vm_of t) \<and> has (ptlb (tlb s ! k)) (tbit i0 b))
          \<longleftrightarrow> (\<exists>b \<in> set [0..<NVM]. b \<noteq> vm_of t \<and> has (tlb s ! k) (tbit i0 b))"
  proof
    assume "\<exists>b \<in> set [0..<NVM]. b \<noteq> sg (vm_of t) \<and> has (ptlb (tlb s ! k)) (tbit i0 b)"
    then obtain b where b: "b < 4" "b \<noteq> sg (vm_of t)" "has (ptlb (tlb s ! k)) (tbit i0 b)" by (auto simp: NVM_def)
    have "has (tlb s ! k) (tbit i0 (sgi b))" using b has_ptlb_tbit[OF i4 sgi_lt[OF b(1)]] sg_sgi[OF b(1)] by simp
    moreover have "sgi b \<noteq> vm_of t"
    proof
      assume "sgi b = vm_of t" then have "sg (sgi b) = sg (vm_of t)" by simp
      then show False using b(2) sg_sgi[OF b(1)] by simp
    qed
    ultimately show "\<exists>b \<in> set [0..<NVM]. b \<noteq> vm_of t \<and> has (tlb s ! k) (tbit i0 b)" using sgi_lt[OF b(1)] by (auto simp: NVM_def)
  next
    assume "\<exists>b \<in> set [0..<NVM]. b \<noteq> vm_of t \<and> has (tlb s ! k) (tbit i0 b)"
    then obtain b where b: "b < 4" "b \<noteq> vm_of t" "has (tlb s ! k) (tbit i0 b)" by (auto simp: NVM_def)
    have "has (ptlb (tlb s ! k)) (tbit i0 (sg b))" using b has_ptlb_tbit[OF i4 b(1)] by simp
    moreover have "sg b \<noteq> sg (vm_of t)" using b sg_inj vm by auto
    ultimately show "\<exists>b \<in> set [0..<NVM]. b \<noteq> sg (vm_of t) \<and> has (ptlb (tlb s ! k)) (tbit i0 b)" using sg_lt[OF b(1)] by (auto simp: NVM_def)
  qed
  have "P (run_guest s t) = (P s)\<lparr>zero_flag := zero_flag s \<or> i0 = 0,
        stale := stale s \<or> (\<exists>b \<in> set [0..<NVM]. b \<noteq> vm_of t \<and> has (tlb s ! k) (tbit i0 b)),
        tlb := (tlb (P s))[pi k := ptlb (add (tlb s ! k) (tbit i0 (vm_of t)))]\<rparr>"
    unfolding run_guest_def Let_def using k by (simp add: dflt_def i0_def reord_tlb P_upd(6)[OF w kl])
  also have "\<dots> = run_guest (P s) (tau t)"
    unfolding run_guest_def Let_def using ck vk vm st ptlb_add[OF m i4 vm(1)] by (simp add: dflt_def i0_def)
  finally show ?thesis .
qed

lemma alloc_P:
  assumes w: "wf s" and vm: "vm < 4"
  shows "alloc_from (P s) (sg vm) i = map_option (\<lambda>(s', w). (P s', w)) (alloc_from s vm i)"
proof (cases "find (\<lambda>j. \<not> has (bitmap s) j) [i..<NIDX]")
  case (Some j)
  have "P (s\<lparr>bitmap := add (bitmap s) j, cur_idx := j, ids := (ids s)[vm := \<lparr>vg = gen s, vi = j\<rparr>]\<rparr>)
      = (P s)\<lparr>bitmap := add (bitmap s) j, cur_idx := j, ids := (ids (P s))[sg vm := \<lparr>vg = gen s, vi = j\<rparr>]\<rparr>"
  proof -
    have w': "wf (s\<lparr>bitmap := add (bitmap s) j, cur_idx := j\<rparr>)" using w by (simp add: wf_def)
    have "s\<lparr>bitmap := add (bitmap s) j, cur_idx := j, ids := (ids s)[vm := \<lparr>vg = gen s, vi = j\<rparr>]\<rparr>
        = (s\<lparr>bitmap := add (bitmap s) j, cur_idx := j\<rparr>)\<lparr>ids := (ids (s\<lparr>bitmap := add (bitmap s) j, cur_idx := j\<rparr>))[vm := \<lparr>vg = gen s, vi = j\<rparr>]\<rparr>"
      by simp
    then show ?thesis using P_upd(2)[OF w' vm] by simp
  qed
  then show ?thesis using Some by (simp add: alloc_from_def Let_def)
qed (simp add: alloc_from_def)

end

context vperm
begin

lemma enter_P:
  assumes i: "inv_r s" and t: "t < 5" and k: "cpu (thr s ! t) = Some k"
  shows "P (enter s t k) = enter (P s) (tau t) (pi k)"
proof -
  have w: "wf s" using i by (simp add: inv_r_def)
  have l: "length (thr s) = 5" using w by (simp add: wf_def)
  have kl: "k < 2" using w k t l by (auto simp: wf_def)
  define s1 where "s1 = set_pc s t Guest"
  have i1: "inv_r s1" unfolding s1_def by (rule inv_r_set_pc[OF i t]) (use k in \<open>simp add: tok_def\<close>)
  have w1: "wf s1" using i1 by (simp add: inv_r_def)
  have l1: "length (thr s1) = 5" "length (vttbr s1) = 2" using w1 by (simp_all add: wf_def)
  have k1: "cpu (thr s1 ! t) = Some k" using k l t by (simp add: s1_def set_pc_def set_thr_def)
  have P1: "P s1 = set_pc (P s) (tau t) Guest" using P_set_pc[OF w t] by (simp add: s1_def)
  have g: "\<exists>c. cpu (thr s1 ! u) = Some c \<and> c < 2" if "u < 5" "tpc (thr s1 ! u) = Guest" for u
  proof -
    have "thr s1 ! u \<in> set (thr s1)" using that l1 by simp
    then have "tok (thr s1 ! u)" "\<forall>c. cpu (thr s1 ! u) = Some c \<longrightarrow> c < 2" using i1 by (auto simp: inv_r_def wf_def)
    then show ?thesis using that by (cases "cpu (thr s1 ! u)") (auto simp: tok_def)
  qed
  define Q where "Q = (\<lambda>(y::state) tt kk u. u \<noteq> tt \<and> tpc (thr y ! u) = Guest \<and> vm_of u \<noteq> vm_of tt
              \<and> vi (vttbr y ! dflt 0 (cpu (thr y ! u))) = vi (vttbr y ! kk))"
  have q: "Q (P s1) (tau t) (pi k) (tau u) = Q s1 t k u" if u: "u < 5" for u
  proof (cases "tpc (thr s1 ! u) = Guest")
    case True
    obtain c where c: "cpu (thr s1 ! u) = Some c" "c < 2" using g[OF u True] by blast
    show ?thesis unfolding Q_def using True c u t kl P_nth(6)[OF u, of s1] P_nth(4)[OF c(2), of s1] P_nth(4)[OF kl, of s1]
        tau_inj[OF u t] vm_tau[OF u] vm_tau[OF t] sg_inj[OF vm_of_lt[OF u] vm_of_lt[OF t]] by (simp add: dflt_def)
  next
    case False then show ?thesis unfolding Q_def using P_nth(6)[OF u, of s1] by (cases "tpc (thr s1 ! u)") simp_all
  qed
  have ex: "(\<exists>u \<in> set [0..<NT]. Q (P s1) (tau t) (pi k) u) = (\<exists>u \<in> set [0..<NT]. Q s1 t k u)"
  proof
    assume "\<exists>u \<in> set [0..<NT]. Q (P s1) (tau t) (pi k) u"
    then obtain u where u: "u < 5" "Q (P s1) (tau t) (pi k) u" by (auto simp: NT_def)
    then have "Q s1 t k (taui u)" using q[OF taui_lt[OF u(1)]] tau_taui[OF u(1)] by simp
    then show "\<exists>u \<in> set [0..<NT]. Q s1 t k u" using taui_lt[OF u(1)] by (auto simp: NT_def)
  next
    assume "\<exists>u \<in> set [0..<NT]. Q s1 t k u"
    then obtain u where u: "u < 5" "Q s1 t k u" by (auto simp: NT_def)
    then show "\<exists>u \<in> set [0..<NT]. Q (P s1) (tau t) (pi k) u" using q[OF u(1)] tau_lt[OF u(1)] by (auto simp: NT_def)
  qed
  define b where "b = (shared s1 \<or> (\<exists>u \<in> set [0..<NT]. Q s1 t k u))"
  have e1: "enter s t k = run_guest (s1\<lparr>shared := b\<rparr>) t"
    unfolding enter_def Let_def s1_def[symmetric] b_def Q_def by simp
  have e2: "enter (P s) (tau t) (pi k) = run_guest ((P s1)\<lparr>shared := b\<rparr>) (tau t)"
    unfolding enter_def Let_def P1[symmetric] b_def ex[symmetric] by (simp add: Q_def)
  have ib: "inv_r (s1\<lparr>shared := b\<rparr>)" using i1 by (simp add: inv_r_def wf_def vms_def)
  show ?thesis unfolding e1 e2 using run_guest_P[OF ib t] k1 by simp
qed

end


section \<open>The permutation commutes with the step\<close>

lemma wf_upd [simp]:
  "wf (s\<lparr>gen := g\<rparr>) = wf s" "wf (s\<lparr>bitmap := b\<rparr>) = wf s" "wf (s\<lparr>cur_idx := i\<rparr>) = wf s" "wf (s\<lparr>locked := l\<rparr>) = wf s"
  "wf (s\<lparr>zero_flag := z\<rparr>) = wf s" "wf (s\<lparr>stale := z\<rparr>) = wf s" "wf (s\<lparr>shared := z\<rparr>) = wf s"
  "wf s \<Longrightarrow> length xs = 4 \<Longrightarrow> wf (s\<lparr>ids := xs\<rparr>)" "wf s \<Longrightarrow> length xs = 2 \<Longrightarrow> wf (s\<lparr>active := xs\<rparr>)"
  "wf s \<Longrightarrow> length xs = 2 \<Longrightarrow> wf (s\<lparr>reserved := xs\<rparr>)" "wf s \<Longrightarrow> length xs = 2 \<Longrightarrow> wf (s\<lparr>vttbr := xs\<rparr>)"
  "wf s \<Longrightarrow> length ms = 2 \<Longrightarrow> wf (s\<lparr>tlb := ms\<rparr>)"
  by (simp_all add: wf_def)

lemma wf_thr_upd [simp]: "wf s \<Longrightarrow> t < 5 \<Longrightarrow> (\<forall>c. cpu x = Some c \<longrightarrow> c < 2) \<Longrightarrow> wf (set_thr s t x)"
  by (auto simp: wf_def set_thr_def dest!: set_upd_dest)

lemma wf_pc_upd [simp]: "wf s \<Longrightarrow> t < 5 \<Longrightarrow> wf (set_pc s t p)"
  by (simp add: set_pc_def wf_set_thr)

lemma set_thr_more [simp]: "thr (set_thr s t x) = (thr s)[t := x]" "active (set_thr s t x) = active s"
  "vttbr (set_thr s t x) = vttbr s" "tlb (set_thr s t x) = tlb s" "locked (set_thr s t x) = locked s"
  "zero_flag (set_thr s t x) = zero_flag s" "stale (set_thr s t x) = stale s" "shared (set_thr s t x) = shared s"
  by (simp_all add: set_thr_def)

lemma ex_nth2: "length xs = 2 \<Longrightarrow> (\<exists>k \<in> set [0..<NCPU]. xs ! k = v) \<longleftrightarrow> v \<in> set xs"
  by (auto simp: NCPU_def in_set_conv_nth)

lemma wf_alloc: "alloc_from s vm i = Some (a, w) \<Longrightarrow> wf s \<Longrightarrow> vm < 4 \<Longrightarrow> wf a"
  by (drule alloc_some(1)) (simp add: wf_def)

context vperm
begin

fun pcmd :: "cmd \<Rightarrow> cmd" where
  "pcmd (SchedIn t k) = SchedIn (tau t) (pi k)" | "pcmd (Preempt t) = Preempt (tau t)" | "pcmd (Next t) = Next (tau t)"
| "pcmd (Fill t) = Fill (tau t)" | "pcmd (Flush t k) = Flush (tau t) (pi k)"

lemma pcmd_in: "c \<in> set cmds \<Longrightarrow> pcmd c \<in> set cmds"
proof (erule cmds_cases)
  fix t k assume "t < 5" "k < 2" "c = SchedIn t k"
  then show ?thesis using tau_lt pi_lt unfolding cmds_def NT_def NCPU_def
    by simp (rule bexI[of _ "tau t"]; auto)
next
  fix t k assume "t < 5" "k < 2" "c = Flush t k"
  then show ?thesis using tau_lt pi_lt unfolding cmds_def NT_def NCPU_def
    by simp (rule bexI[of _ "tau t"]; auto)
qed (auto simp: cmds_def NT_def NCPU_def tau_lt)

lemma Pu [simp]:
  "wf s \<Longrightarrow> t < 5 \<Longrightarrow> P (set_thr s t x) = set_thr (P s) (tau t) (pth x)"
  "wf s \<Longrightarrow> v < 4 \<Longrightarrow> xs = ids s \<Longrightarrow> P (s\<lparr>ids := xs[v := y]\<rparr>) = (P s)\<lparr>ids := (ids (P s))[sg v := y]\<rparr>"
  "wf s \<Longrightarrow> k < 2 \<Longrightarrow> xs = active s \<Longrightarrow> P (s\<lparr>active := xs[k := y]\<rparr>) = (P s)\<lparr>active := (active (P s))[pi k := y]\<rparr>"
  "wf s \<Longrightarrow> k < 2 \<Longrightarrow> xs = reserved s \<Longrightarrow> P (s\<lparr>reserved := xs[k := y]\<rparr>) = (P s)\<lparr>reserved := (reserved (P s))[pi k := y]\<rparr>"
  "wf s \<Longrightarrow> k < 2 \<Longrightarrow> xs = vttbr s \<Longrightarrow> P (s\<lparr>vttbr := xs[k := y]\<rparr>) = (P s)\<lparr>vttbr := (vttbr (P s))[pi k := y]\<rparr>"
  "wf s \<Longrightarrow> k < 2 \<Longrightarrow> ms = tlb s \<Longrightarrow> P (s\<lparr>tlb := ms[k := m]\<rparr>) = (P s)\<lparr>tlb := (tlb (P s))[pi k := ptlb m]\<rparr>"
  "wf s \<Longrightarrow> xs = reserved s \<Longrightarrow> P (s\<lparr>reserved := map f xs\<rparr>) = (P s)\<lparr>reserved := map f (reserved (P s))\<rparr>"
  "wf s \<Longrightarrow> t < 5 \<Longrightarrow> P (set_pc s t p) = set_pc (P s) (tau t) (ppc p)"
  using P_upd P_resmap P_set_pc by simp_all

lemma ppc_if [simp]: "ppc (if b then x else y) = (if b then ppc x else ppc y)" by simp

lemma set_res_P: "wf s \<Longrightarrow> set (reserved (P s)) = set (reserved s)"
proof -
  assume w: "wf s"
  have l: "length (reserved s) = 2" using w by (simp add: wf_def)
  have "set (reserved (P s)) = set (map (\<lambda>c. reserved s ! pii c) [0..<2])" by (simp add: P_def NCPU_def del: set_map)
  also have "\<dots> = set (reserved s)" by (rule set_perm) (use l pii_lt surj_pii in auto)
  finally show ?thesis .
qed

lemma alloc_tlb0: "wf s \<Longrightarrow> vm < 4 \<Longrightarrow> alloc_from ((P s)\<lparr>tlb := replicate NCPU 0\<rparr>) (sg vm) i
    = map_option (\<lambda>(a, w). (P a, w)) (alloc_from (s\<lparr>tlb := replicate NCPU 0\<rparr>) vm i)"
  using alloc_P[of "s\<lparr>tlb := replicate NCPU 0\<rparr>" vm i] P_tlb0[of s] by (simp add: NCPU_def)

lemma is_roll_P: "wf s \<Longrightarrow> c \<in> set cmds \<Longrightarrow> is_roll (P s) (pcmd c) \<longleftrightarrow> is_roll s c"
  by (erule cmds_cases) (auto simp: is_roll_def P_nth(6) ppc_eq tau_inj)

lemma P_rstep:
  assumes i: "inv_r s" and c: "c \<in> set cmds"
  shows "rstep r (P s) (pcmd c) = map_option P (rstep r s c)"
proof -
  have w: "wf s" using i by (simp add: inv_r_def)
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    "length (tlb s) = 2" "length (thr s) = 5" using w by (simp_all add: wf_def)
  have cpus: "\<And>t k. t < 5 \<Longrightarrow> cpu (thr s ! t) = Some k \<Longrightarrow> k < 2" using w l by (auto simp: wf_def)
  have tk: "\<And>t. t < 5 \<Longrightarrow> tok (thr s ! t)" using i l by (auto simp: inv_r_def)
  have run: "\<And>t. t < 5 \<Longrightarrow> tpc (thr s ! t) \<noteq> Off \<Longrightarrow> \<exists>k. cpu (thr s ! t) = Some k \<and> k < 2"
    using tk cpus by (metis option.exhaust tok_def)
  from c show ?thesis
  proof (cases rule: cmds_cases)
    case (1 t k)
    have e: "(\<exists>x \<in> set (thr (P s)). cpu x = Some (pi k)) \<longleftrightarrow> (\<exists>x \<in> set (thr s). cpu x = Some k)"
      using cpu_P_iff[OF w pi_lt[OF 1(2)]] pii_pi[OF 1(2)] by simp
    show ?thesis using 1 e l w P_nth(6)[OF 1(1), of s] vm_tau[OF 1(1)] vm_of_lt[OF 1(1)] P_nth(1)[OF vm_of_lt[OF 1(1)], of s]
      by (auto simp: rstep_def Let_def ppc_eq)
  next
    case (2 t) show ?thesis
    proof (cases "tpc (thr s ! t) = Loaded")
      case True
      then obtain k where k: "cpu (thr s ! t) = Some k" "k < 2" using run[OF 2(1)] by auto
      show ?thesis using 2 True k l w P_nth(6)[OF 2(1), of s] by (simp add: rstep_def dflt_def)
    next
      case False then show ?thesis using 2 P_nth(6)[OF 2(1), of s] by (simp add: rstep_def ppc_eq)
    qed
  next
    case (4 t) show ?thesis
    proof (cases "tpc (thr s ! t) = Guest")
      case True
      then obtain k where k: "cpu (thr s ! t) = Some k" "k < 2" using run[OF 4(1)] by auto
      show ?thesis using 4 True P_nth(6)[OF 4(1), of s] run_guest_P[OF i 4(1) k(1)] by (simp add: rstep_def)
    next
      case False then show ?thesis using 4 P_nth(6)[OF 4(1), of s] by (simp add: rstep_def ppc_eq)
    qed
  next
    case (5 t k) show ?thesis
    proof (cases "tpc (thr s ! t)")
      case (RollFlush m)
      have m: "m < 3" using tk[OF 5(1)] RollFlush by (simp add: tok_def)
      have a4: "add m k < 4" using add_lt[of m 2 k] m 5(2) by simp
      have pa: "pmask (add m k) = add (pmask m) (pi k)" using pmask_add[of m k] m 5(2) by simp
      have p3: "add (pmask m) (pi k) = 3 \<longleftrightarrow> add m k = 3" using pmask3[OF a4] pa by simp
      show ?thesis using 5 RollFlush l w P_nth(6)[OF 5(1), of s] P_nth(2,3)[OF 5(2), of s] has_pmask_pi[OF 5(2), of m] pa p3
        by (simp add: rstep_def Let_def NCPU_def)
    qed (use 5 P_nth(6)[OF 5(1), of s] in \<open>simp_all add: rstep_def\<close>)
  next
    case (3 t)
    have th: "thr (P s) ! tau t = pth (thr s ! t)" using P_nth(6)[OF 3(1)] .
    have vm: "vm_of t < 4" "vm_of (tau t) = sg (vm_of t)" using vm_of_lt[OF 3(1)] vm_tau[OF 3(1)] by simp_all
    show ?thesis
    proof (cases "cpu (thr s ! t)")
      case None then show ?thesis using 3 th by (simp add: rstep_def)
    next
      case (Some k)
      have k: "k < 2" using cpus[OF 3(1) Some] .
      have nx: "rstep r s c = (if tpc (thr s ! t) = RollGen then Some (set_pc (s\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0))
                 else next_step r s t k)"
        using 3 Some by (simp add: rstep_def)
      have nx': "rstep r (P s) (pcmd c) = (if tpc (thr s ! t) = RollGen
                 then Some (set_pc ((P s)\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) (tau t) (RollFlush 0))
                 else next_step r (P s) (tau t) (pi k))"
        using 3 Some th by (simp add: rstep_def ppc_eq)
      note F = 3(1) Some k th vm l w P_nth(1)[OF vm(1), of s] P_nth(2,3,4,5)[OF k, of s] tau_lt[OF 3(1)]
      show ?thesis
      proof (cases "tpc (thr s ! t)")
        case RollGen then show ?thesis unfolding nx nx' using F by simp
      next
        case Off then show ?thesis unfolding nx nx' using F by (simp add: next_step_def)
      next
        case Loaded then show ?thesis unfolding nx nx' using F enter_P[OF i 3(1) Some]
          by (cases "fixed r") (simp_all add: next_step_def Let_def)
      next
        case ReadId then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case ReadActive then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case Check then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case Cmpxchg then show ?thesis unfolding nx nx' using F
          by (cases "active s ! k = told (thr s ! t)") (simp_all add: next_step_def Let_def)
      next
        case Lock then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case Reread then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case (RollFlush m) then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case SetActive then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case Guest then show ?thesis unfolding nx nx' using F by (simp add: next_step_def Let_def)
      next
        case LoadVttbr
        have iv: "inv_r (s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr>)" using inv_r_vttbr[OF i k vm(1)] .
        have e: "P (enter (s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr>) t k)
            = enter ((P s)\<lparr>vttbr := (vttbr (P s))[pi k := ids s ! vm_of t]\<rparr>) (tau t) (pi k)"
          using enter_P[OF iv 3(1)] Some w k by simp
        show ?thesis unfolding nx nx' using F LoadVttbr e enter_P[OF i 3(1) Some]
          by (cases "fixed r"; cases "updated (thr s ! t)") (simp_all add: next_step_def Let_def)
      next
        case RollTlbi
        show ?thesis
        proof (cases "tlbi_on_rollover r")
          case True
          let ?s1 = "s\<lparr>tlb := replicate NCPU 0\<rparr>"
          have w1: "wf ?s1" using w by (simp add: NCPU_def)
          show ?thesis
          proof (cases "alloc_from ?s1 (vm_of t) 1")
            case None then show ?thesis unfolding nx nx' using F RollTlbi True alloc_tlb0[OF w vm(1)]
              by (simp add: next_step_def Let_def)
          next
            case (Some p)
            obtain a b where p: "p = (a, b)" by (cases p)
            have wa: "wf a" using wf_alloc[OF Some[unfolded p] w1 vm(1)] .
            have ta: "thr a = thr ?s1" using alloc_thr Some p by blast
            show ?thesis unfolding nx nx' using F RollTlbi True alloc_tlb0[OF w vm(1)] Some p wa ta P_nth(6)[OF 3(1), of a]
              by (simp add: next_step_def Let_def)
          qed
        next
          case False
          show ?thesis
          proof (cases "alloc_from s (vm_of t) 1")
            case None then show ?thesis unfolding nx nx' using F RollTlbi False alloc_P[OF w vm(1)]
              by (simp add: next_step_def Let_def)
          next
            case (Some p)
            obtain a b where p: "p = (a, b)" by (cases p)
            have wa: "wf a" using wf_alloc[OF Some[unfolded p] w vm(1)] .
            have ta: "thr a = thr s" using alloc_thr Some p by blast
            show ?thesis unfolding nx nx' using F RollTlbi False alloc_P[OF w vm(1)] Some p wa ta P_nth(6)[OF 3(1), of a]
              by (simp add: next_step_def Let_def)
          qed
        qed
      next
        case NewVmid
        let ?th = "thr s ! t" and ?vm = "vm_of t"
        define s0 where "s0 = set_thr s t (?th\<lparr>updated := True\<rparr>)"
        define v where "v = ids s0 ! ?vm"
        define nv where "nv = \<lparr>vg = gen s0, vi = vi v\<rparr>"
        define hit where "hit = (\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v)"
        define s1 where "s1 = s0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr>"
        have w0: "wf s0" unfolding s0_def using w 3 Some k by simp
        have w1: "wf s1" using w0 by (simp add: s1_def wf_def)
        have ns: "next_step r s t k = (if v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap s0) (vi v)) then
              Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>) t
                            ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
            else (let s2 = (if v \<noteq> ZERO then s1 else s0) in
              case alloc_from s2 ?vm (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
          unfolding s1_def hit_def nv_def v_def s0_def using NewVmid by (simp add: next_step_def Let_def)
        have r0: "set_thr (P s) (tau t) ((thr (P s) ! tau t)\<lparr>updated := True\<rparr>) = P s0"
          unfolding s0_def th using w 3(1) by simp
        have rv: "ids (P s0) ! vm_of (tau t) = v" unfolding vm(2) v_def using P_nth(1)[OF vm(1)] by simp
        have rnv: "\<lparr>vg = gen (P s0), vi = vi v\<rparr> = nv" by (simp add: nv_def)
        have rhit: "(\<exists>k \<in> set [0..<NCPU]. reserved (P s0) ! k = v) = hit"
          unfolding hit_def using ex_nth2[of "reserved (P s0)" v] ex_nth2[of "reserved s0" v] set_res_P[OF w0] w0
          by (simp add: wf_def)
        have rs1: "(P s0)\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved (P s0))\<rparr> = P s1"
          unfolding s1_def using P_resmap[OF w0] by simp
        have nv': "tpc (thr (P s) ! tau t) = NewVmid" using NewVmid th by simp
        have ns': "next_step r (P s) (tau t) (pi k) = (if v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap (P s0)) (vi v)) then
              Some (set_thr ((P s1)\<lparr>bitmap := add (bitmap (P s1)) (vi v), ids := (ids (P s1))[vm_of (tau t) := nv]\<rparr>) (tau t)
                            ((thr (P s1) ! tau t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
            else (let s2 = (if v \<noteq> ZERO then P s1 else P s0) in
              case alloc_from s2 (vm_of (tau t)) (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 (tau t) ((thr s3 ! tau t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 (tau t) RollGen)))"
          unfolding next_step_def Let_def r0 rv rnv rhit rs1 nv' pc.case by (rule refl)
        have g: "rstep r s c = next_step r s t k" "rstep r (P s) (pcmd c) = next_step r (P s) (tau t) (pi k)"
          using nx nx' NewVmid by simp_all
        show ?thesis
        proof (cases "v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap s0) (vi v))")
          case True
          have "wf (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>)" using w1 vm(1) by (simp add: wf_def)
          then show ?thesis unfolding g ns ns' using True w1 vm 3(1) P_nth(6)[OF 3(1), of s1] by simp
        next
          case False
          let ?s2 = "if v \<noteq> ZERO then s1 else s0"
          have w2: "wf ?s2" using w0 w1 by simp
          have r2: "(if v \<noteq> ZERO then P s1 else P s0) = P ?s2" by simp
          show ?thesis
          proof (cases "alloc_from ?s2 ?vm (cur_idx ?s2)")
            case None then show ?thesis unfolding g ns ns' P_simps(2) if_not_P[OF False] Let_def r2 vm(2) alloc_P[OF w2 vm(1)]
              using w2 3(1) by simp
          next
            case (Some p)
            obtain a b where p: "p = (a, b)" by (cases p)
            have wa: "wf a" using wf_alloc[OF Some[unfolded p] w2 vm(1)] .
            show ?thesis unfolding g ns ns' P_simps(2) if_not_P[OF False] Let_def r2 vm(2) alloc_P[OF w2 vm(1)]
              using Some p wa 3(1) P_nth(6)[OF 3(1), of a] by simp
          qed
        qed
      qed
    qed
  qed
qed

end


section \<open>Renaming, values that are not read, and labels\<close>

lemma rv_id' [simp]: "rv id = id" by (rule ext) (simp add: rv_def)
lemma rth_id' [simp]: "rth id = id" by (rule ext) (simp add: rth_def)
lemma rename_id [simp]: "rename id s = s" by (simp add: rename_def)

lemma rv_comp: "rv g (rv f v) = rv (g \<circ> f) v" by (simp add: rv_def)
lemma rth_comp: "rth g (rth f x) = rth (g \<circ> f) x" by (simp add: rth_def rv_comp)
lemma rename_comp: "rename g (rename f s) = rename (g \<circ> f) s"
  by (simp add: rename_def map_map comp_def rv_comp rth_comp)

lemma wf_rename: "wf s \<Longrightarrow> wf (rename f s)" by (simp add: wf_def)

lemma vms_rename: assumes "f 0 = 0" "f 1 = 1" shows "vms (rename f s) = rv f ` vms s"
  unfolding vms_def using assms by (simp add: image_Un image_image)

lemma labels_rename: assumes "f 0 = 0" "f 1 = 1" shows "labels (rename f s) = f ` labels s"
  unfolding labels_def vms_rename[OF assms] by (simp add: image_image)

lemma ok_iff: "ok s \<longleftrightarrow> \<not> zero_flag s \<and> \<not> stale s \<and> \<not> shared s \<and>
     (\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"
proof -
  have "(\<forall>a \<in> set [0..<4]. \<forall>b \<in> set [0..<a]. \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))
      \<longleftrightarrow> (\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"
  proof
    assume h: "\<forall>a \<in> set [0..<4]. \<forall>b \<in> set [0..<a]. \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    show "\<forall>a < 4. \<forall>b < 4. a \<noteq> b \<longrightarrow> \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
    proof (intro allI impI)
      fix a b :: nat assume a: "a < 4" and b: "b < 4" and ab: "a \<noteq> b"
      show "\<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)"
      proof (cases "b < a")
        case True then show ?thesis using h a by simp
      next
        case False then have "a < b" using ab by simp
        then have "\<not> (ids s ! b = ids s ! a \<and> vg (ids s ! b) = gen s)" using h b by simp
        then show ?thesis by auto
      qed
    qed
  qed auto
  then show ?thesis unfolding ok_def NVM_def by simp
qed

lemma ok_rename: assumes w: "wf s" and f: "ren_ok f s" shows "ok (rename f s) = ok s"
proof -
  have inj: "inj_on f (labels s)" using f by (simp add: ren_ok_def)
  have l: "length (ids s) = 4" using w by (simp add: wf_def)
  have e: "a < 4 \<Longrightarrow> b < 4 \<Longrightarrow> (rv f (ids s ! a) = rv f (ids s ! b) \<and> f (vg (ids s ! a)) = f (gen s))
      \<longleftrightarrow> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s)" for a b
    using rv_eq_iff[OF inj, of "ids s ! a" "ids s ! b"] inj_on_eq_iff[OF inj, of "vg (ids s ! a)" "gen s"] l by simp
  show ?thesis unfolding ok_iff using l e by simp
qed

lemma sim_ok: "sim r s x \<Longrightarrow> ok s = ok x" by (simp add: sim_def ok_def)

lemma map_fix: "map h xs = xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> h x = x"
  using map_eq_conv[of h xs "\<lambda>x. x"] by simp

lemma rename_eq_id: assumes e: "rename f s = s" and f: "f 0 = 0" "f 1 = 1" shows "\<forall>l \<in> labels s. f l = l"
proof
  fix l assume "l \<in> labels s"
  then consider "l = gen s" | v where "v \<in> vms s" "l = vg v" by (auto simp: labels_def)
  then show "f l = l"
  proof cases
    case 1 then show ?thesis using arg_cong[OF e, of gen] by simp
  next
    case 2
    have m: "map (rv f) (ids s) = ids s" "map (rv f) (active s) = active s" "map (rv f) (reserved s) = reserved s"
      "map (rv f) (vttbr s) = vttbr s" "map (rth f) (thr s) = thr s"
      using arg_cong[OF e, of ids] arg_cong[OF e, of active] arg_cong[OF e, of reserved] arg_cong[OF e, of vttbr]
        arg_cong[OF e, of thr] by simp_all
    have t: "x \<in> set (thr s) \<Longrightarrow> rv f (tv x) = tv x \<and> rv f (told x) = told x" for x
    proof -
      assume "x \<in> set (thr s)"
      then have e: "rth f x = x" using map_fix[OF m(5)] by blast
      have "tv (rth f x) = tv x" "told (rth f x) = told x" by (subst e, rule refl)+
      then show ?thesis by simp
    qed
    have e: "rv f v = v" using 2(1) m(1-4)[THEN map_fix] t f by (auto simp: vms_def)
    have "vg (rv f v) = vg v" by (subst e) (rule refl)
    then show ?thesis using 2(2) by simp
  qed
qed

lemma ren_ok_mono: "ren_ok f s \<Longrightarrow> labels t \<subseteq> labels s \<Longrightarrow> ren_ok f t"
  by (auto simp: ren_ok_def intro: inj_on_subset)

lemma ren_ok_comp: "ren_ok g X \<Longrightarrow> ren_ok f D \<Longrightarrow> f ` labels D \<subseteq> labels X \<Longrightarrow> ren_ok (g \<circ> f) D"
  unfolding ren_ok_def by (auto intro!: comp_inj_on intro: inj_on_subset)

lemma ren_ok_roll:
  assumes f: "ren_ok f x" and f255: "\<forall>l \<in> labels x. f l < 255" and g: "g \<notin> labels x" "2 \<le> g"
    and L: "labels y \<subseteq> insert g (labels x)"
  shows "ren_ok (f(g := 255)) y"
proof -
  have inj: "inj_on f (labels x)" using f by (simp add: ren_ok_def)
  have "inj_on (f(g := 255)) (insert g (labels x))"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> insert g (labels x)" and b: "b \<in> insert g (labels x)" and e: "(f(g := 255)) a = (f(g := 255)) b"
    show "a = b"
    proof (cases "a = g")
      case True then show ?thesis using b e f255 g by (cases "b = g") (auto split: if_splits)
    next
      case False
      show ?thesis
      proof (cases "b = g")
        case True then show ?thesis using a e f255 False by auto
      next
        case bF: False then show ?thesis using a b e False inj by (auto dest: inj_onD)
      qed
    qed
  qed
  then have "inj_on (f(g := 255)) (labels y)" using inj_on_subset L by blast
  then show ?thesis using f g by (simp add: ren_ok_def)
qed

lemma gen_fresh: "inv_r x \<Longrightarrow> gen x + 1 \<notin> labels x"
  by (auto simp: inv_r_def labels_def vok_def)

lemma gen_ge1: "inv_r x \<Longrightarrow> 1 \<le> gen x"
proof -
  assume "inv_r x"
  then have "vok (gen x) INVALID" by (simp add: inv_r_def vms_def)
  then show ?thesis by (simp add: vok_def INVALID_def)
qed

text \<open>A step that is not a rollover brings in no new label: renaming a label that is not in use does
  not change the step (rename_step0), so the label cannot appear after it.\<close>
lemma labels_step:
  assumes w: "wf x" and c: "c \<in> set cmds" and nr: "\<not> is_roll x c" and st: "rstep r x c = Some y"
  shows "labels y \<subseteq> labels x"
proof
  fix l assume ly: "l \<in> labels y"
  show "l \<in> labels x"
  proof (rule ccontr)
    assume lx: "l \<notin> labels x"
    have z: "0 \<in> labels x" "1 \<in> labels x" by (auto simp: labels_def vms_def ZERO_def INVALID_def intro!: image_eqI)
    have "l \<noteq> 0" "l \<noteq> 1" using lx z by metis+
    then have l2: "2 \<le> l" by presburger
    have fin: "finite (labels x \<union> labels y)" by (simp add: labels_def vms_def)
    define N where "N = Suc (Max (labels x \<union> labels y))"
    have N1: "N \<notin> labels x"
    proof
      assume "N \<in> labels x"
      then have "N \<le> Max (labels x \<union> labels y)" using Max_ge[OF fin] by blast
      then show False by (simp add: N_def)
    qed
    have "l \<le> Max (labels x \<union> labels y)" using Max_ge[OF fin] ly by blast
    then have N: "N \<notin> labels x" "l < N" using N1 by (simp_all add: N_def)
    define f where "f = id(l := N)"
    have fx: "\<forall>a \<in> labels x. f a = a" using lx by (auto simp: f_def)
    have fo: "ren_ok f x"
    proof -
      have "inj_on f (labels x)" by (rule inj_onI) (use fx in auto)
      then show ?thesis using l2 N by (auto simp: ren_ok_def f_def)
    qed
    have ido: "ren_ok id x" by (simp add: ren_ok_def)
    have rx: "rename f x = x" using rename_cong[of x f id] fx by simp
    have "step0 r (rename f x) c = map_option (rename f) (rstep r x c)" by (rule rename_step0[OF w fo c nr])
    moreover have "step0 r (rename id x) c = map_option (rename id) (rstep r x c)" by (rule rename_step0[OF w ido c nr])
    ultimately have "rename f y = y" using rx st by simp
    then have "\<forall>a \<in> labels y. f a = a" using rename_eq_id[of f y] l2 by (simp add: f_def)
    then have "f l = l" using ly by blast
    then show False using N by (simp add: f_def)
  qed
qed

lemma map_upd_same: "t < length xs \<Longrightarrow> (map h xs)[t := h (xs ! t)] = map h xs"
  by (metis list_update_id nth_map)

lemma labels_roll:
  assumes w: "wf x" and c: "c \<in> set cmds" and ro: "is_roll x c" and st: "rstep r x c = Some y"
  shows "labels y \<subseteq> insert (gen x + 1) (labels x)"
proof -
  obtain t where t: "c = Next t" "cpu (thr x ! t) \<noteq> None" "tpc (thr x ! t) = RollGen" using ro by (auto simp: is_roll_def)
  have t5: "t < 5" using c t(1) by (auto simp: cmds_def NT_def NCPU_def)
  have l: "length (thr x) = 5" using w by (simp add: wf_def)
  have y: "y = set_pc (x\<lparr>gen := gen x + 1, bitmap := 0\<rparr>) t (RollFlush 0)" using st t by (simp add: rstep_def)
  have "map tv (thr y) = map tv (thr x)" "map told (thr y) = map told (thr x)"
    using map_upd_same[of t "thr x" tv] map_upd_same[of t "thr x" told] t5 l
    by (simp_all add: y set_pc_def set_thr_def map_update)
  then have "vms y = vms x" unfolding vms_def by (simp add: y set_pc_def set_thr_def flip: set_map)
  then show ?thesis by (auto simp: labels_def y set_pc_def set_thr_def)
qed

lemma dth_simps [simp]: "cpu (dth x) = cpu x" "tpc (dth x) = tpc x" by (simp_all add: dth_def)

lemma dead_simps [simp]: "gen (dead s) = gen s" "ids (dead s) = ids s" "active (dead s) = active s"
  "reserved (dead s) = reserved s" "thr (dead s) = map dth (thr s)" "bitmap (dead s) = bitmap s"
  "cur_idx (dead s) = cur_idx s" "locked (dead s) = locked s" "tlb (dead s) = tlb s"
  "zero_flag (dead s) = zero_flag s" "stale (dead s) = stale s" "shared (dead s) = shared s"
  by (simp_all add: dead_dth)

lemma wf_dead: "wf s \<Longrightarrow> wf (dead s)" by (auto simp: wf_def dead_dth NCPU_def)

lemma vms_dead: assumes w: "wf s" shows "vms (dead s) \<subseteq> vms s"
proof
  have l: "length (vttbr s) = 2" using w by (simp add: wf_def)
  have vt: "x \<in> set (vttbr (dead s)) \<Longrightarrow> x \<in> vms s" for x using l by (auto simp: dead_dth NCPU_def vms_def split: if_splits)
  have d: "x \<in> set (thr s) \<Longrightarrow> tv (dth x) \<in> vms s \<and> told (dth x) \<in> vms s" for x
    by (auto simp: dth_def vms_def intro: imageI)
  fix v assume "v \<in> vms (dead s)"
  then consider "v \<in> set (ids s) \<union> set (active s) \<union> set (reserved s) \<union> {ZERO, INVALID}" | "v \<in> set (vttbr (dead s))"
    | x where "x \<in> set (thr s)" "v = tv (dth x) \<or> v = told (dth x)"
    unfolding vms_def[of "dead s"] by auto
  then show "v \<in> vms s" using vt d by cases (auto simp: vms_def)
qed

lemma labels_dead: "wf s \<Longrightarrow> labels (dead s) \<subseteq> labels s"
  using vms_dead by (auto simp: labels_def dead_dth)

lemma inv_r_dead: "inv_r s \<Longrightarrow> inv_r (dead s)"
proof -
  assume i: "inv_r s"
  have w: "wf s" using i by (simp add: inv_r_def)
  have "tok x \<Longrightarrow> tok (dth x)" for x by (auto simp: tok_def dth_def)
  then show ?thesis using i w wf_dead[OF w] vms_dead[OF w] by (auto simp: inv_r_def dead_dth)
qed

lemma sim_dead: assumes w: "wf s" shows "sim r s (dead s)"
proof -
  have l: "length (vttbr s) = 2" using w by (simp add: wf_def)
  have t: "tsim x (dth x)" for x by (simp add: tsim_def dth_def TV_def TO_def UP_def)
  have v: "c < 2 \<Longrightarrow> live r (thr s) c \<Longrightarrow> vttbr s ! c = vttbr (dead s) ! c" for c
    by (auto simp: dead_dth NCPU_def live_def)
  show ?thesis using l t v by (simp add: sim_def dead_dth NCPU_def)
qed

lemma tsim_trans: "tsim x y \<Longrightarrow> tsim y z \<Longrightarrow> tsim x z" by (auto simp: tsim_def)

lemma sim_trans: assumes a: "sim r a b" and b: "sim r b c" shows "sim r a c"
proof -
  have lv: "live r (thr b) = live r (thr a)" using sim_live[OF a] .
  have t: "t < length (thr a) \<Longrightarrow> tsim (thr a ! t) (thr c ! t)" for t
    using a b tsim_trans[of "thr a ! t" "thr b ! t" "thr c ! t"] by (simp add: sim_def)
  have v: "k < length (vttbr a) \<Longrightarrow> live r (thr a) k \<Longrightarrow> vttbr a ! k = vttbr c ! k" for k
    using a b lv by (simp add: sim_def)
  show ?thesis using a b t v by (simp add: sim_def)
qed

lemma dth_rth: "f 0 = 0 \<Longrightarrow> dth (rth f x) = rth f (dth x)" by (simp add: dth_def rth_def)

lemma dead_rename: assumes f: "f 0 = 0" and w: "wf s" shows "dead (rename f s) = rename f (dead s)"
proof (rule state.equality)
  have l: "length (vttbr s) = 2" using w by (simp add: wf_def)
  show "vttbr (dead (rename f s)) = vttbr (rename f (dead s))"
    by (rule nth_equalityI) (use l f in \<open>auto simp: dead_dth NCPU_def dth_def rth_def\<close>)
  show "thr (dead (rename f s)) = thr (rename f (dead s))" using dth_rth[of f, OF f] by (simp add: dead_dth)
qed (simp_all add: dead_dth)

lemma foldl_min_in: "foldl (\<lambda>b x. if lexle (ordkey b) (ordkey x) then b else x) c cs \<in> set (c # cs)"
proof (induction cs arbitrary: c)
  case (Cons x cs)
  show ?case using Cons.IH[of "if lexle (ordkey c) (ordkey x) then c else x"] by auto
qed simp

lemma canon_cases:
  "canon r z = canon_gen (dead z) \<or> (\<exists>p \<in> set perms. \<exists>sw. canon r z = canon_gen (permute (dead z) p sw))"
proof (cases "sym r")
  case False then show ?thesis by (simp add: canon_def Let_def)
next
  case True
  let ?L = "concat (map (\<lambda>p. map (\<lambda>sw. canon_gen (permute (dead z) p sw)) [False, True]) perms)"
  obtain c cs where L: "?L = c # cs" by (simp add: perms_def)
  have "canon r z \<in> set ?L" using True foldl_min_in[of c cs] L by (simp add: canon_def Let_def)
  then show ?thesis by auto
qed

section \<open>The twelve permutations of the reduced model\<close>

definition sgp :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where "sgp p v = (if v = 0 then 0 else p ! (v - 1))"
definition sgip :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where "sgip p w = (if w = 0 then 0 else idx p w + 1)"
definition pip :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "pip sw c = (if sw then NCPU - 1 - c else c)"

lemma all4: "(\<forall>v < 4. P v) \<longleftrightarrow> P 0 \<and> P 1 \<and> P 2 \<and> P (3::nat)"
proof
  assume "P 0 \<and> P 1 \<and> P 2 \<and> P 3"
  moreover have "v < 4 \<Longrightarrow> v = 0 \<or> v = 1 \<or> v = 2 \<or> v = 3" for v :: nat by presburger
  ultimately show "\<forall>v < 4. P v" by auto
qed auto

lemma all2: "(\<forall>c < 2. P c) \<longleftrightarrow> P 0 \<and> P (1::nat)"
proof
  assume "P 0 \<and> P 1"
  moreover have "c < 2 \<Longrightarrow> c = 0 \<or> c = 1" for c :: nat by presburger
  ultimately show "\<forall>c < 2. P c" by auto
qed auto

lemma vperm_perms: assumes p: "p \<in> set perms" shows "vperm (sgp p) (sgip p) (pip sw) (pip sw)"
proof -
  have sg: "(\<forall>v < 4. sgp p v < 4) \<and> (\<forall>v < 4. sgip p v < 4) \<and> (\<forall>v < 4. sgip p (sgp p v) = v) \<and> (\<forall>v < 4. sgp p (sgip p v) = v)"
    using p unfolding all4 perms_def by (auto simp: sgp_def sgip_def)
  have cp: "(\<forall>c < 2. pip sw c < 2) \<and> (\<forall>c < 2. pip sw (pip sw c) = c)"
    unfolding all2 by (cases sw) (simp_all add: pip_def NCPU_def)
  show ?thesis unfolding vperm_def using sg cp by (simp add: sgp_def)
qed

lemma len_foldl_upd: "length (foldl (\<lambda>r v. r[f v := F v]) ys L) = length ys"
  by (induction L arbitrary: ys) simp_all

lemma upd_nth_perm:
  assumes "length ys = n" "m \<le> n" "j < n" and f: "\<forall>v < n. f v < n \<and> g (f v) = v" and g: "\<forall>w < n. g w < n \<and> f (g w) = w"
  shows "foldl (\<lambda>r v. r[f v := F v]) ys [0..<m] ! j = (if g j < m then F (g j) else ys ! j)"
  using assms(2)
proof (induction m)
  case (Suc m)
  have e: "f m = j \<longleftrightarrow> g j = m" using f g Suc.prems assms(3) by (metis Suc_le_lessD)
  have l: "j < length (foldl (\<lambda>r v. r[f v := F v]) ys [0..<m])" using assms(1,3) by (simp add: len_foldl_upd)
  show ?case using Suc e l by (auto simp: nth_list_update)
qed simp

lemma foldl_perm:
  assumes "length xs = n" "\<forall>v < n. f v < n \<and> g (f v) = v" "\<forall>w < n. g w < n \<and> f (g w) = w"
  shows "foldl (\<lambda>r v. r[f v := F v]) xs [0..<n] = map (\<lambda>w. F (g w)) [0..<n]"
  by (rule nth_equalityI) (use assms upd_nth_perm[of xs n n _ f g F] in \<open>auto simp: len_foldl_upd\<close>)

lemma permute_P:
  assumes p: "p \<in> set perms" and w: "wf s"
  shows "permute s p sw = vperm.P (sgp p) (sgip p) (pip sw) (pip sw) s"
proof -
  interpret vperm "sgp p" "sgip p" "pip sw" "pip sw" by (rule vperm_perms[OF p])
  have l: "length (ids s) = NVM" "length (active s) = NCPU" "length (reserved s) = NCPU" "length (vttbr s) = NCPU"
    "length (tlb s) = NCPU" "length (thr s) = NT" using w by (simp_all add: wf_def NVM_def NCPU_def NT_def)
  have sg: "\<forall>v < NVM. sgp p v < NVM \<and> sgip p (sgp p v) = v" "\<forall>w < NVM. sgip p w < NVM \<and> sgp p (sgip p w) = w"
    using sg_lt sgi_lt sgi_sg sg_sgi by (simp_all add: NVM_def)
  have cp: "\<forall>v < NCPU. pip sw v < NCPU \<and> pip sw (pip sw v) = v"
    using pi_lt pii_pi by (simp add: NCPU_def)
  have tt: "t < 5 \<Longrightarrow> (if t < 2 then t else sgp p (VCPU_VM ! t) + 1) = tau t" for t
    using t5[of t] by (auto simp: tau_def VCPU_VM_def)
  have th: "\<forall>v < NT. (if v < 2 then v else sgp p (VCPU_VM ! v) + 1) < NT \<and> taui (if v < 2 then v else sgp p (VCPU_VM ! v) + 1) = v"
    "\<forall>w < NT. taui w < NT \<and> (if taui w < 2 then taui w else sgp p (VCPU_VM ! taui w) + 1) = w"
    using tt tau_lt taui_tau taui_lt tau_taui by (simp_all add: NT_def)
  have e1: "foldl (\<lambda>r v. r[sgp p v := ids s ! v]) (ids s) [0..<NVM] = map (\<lambda>w. ids s ! sgip p w) [0..<NVM]"
    by (rule foldl_perm[OF l(1) sg])
  have e2: "foldl (\<lambda>r c. r[pip sw c := xs ! c]) xs [0..<NCPU] = map (\<lambda>c. xs ! pip sw c) [0..<NCPU]"
    if "length xs = NCPU" for xs :: "vmid list"
    by (rule foldl_perm[OF that cp cp])
  have e3: "foldl (\<lambda>r c. r[pip sw c := ptlb (tlb s ! c)]) (tlb s) [0..<NCPU] = map (\<lambda>c. ptlb (tlb s ! pip sw c)) [0..<NCPU]"
    by (rule foldl_perm[OF l(5) cp cp])
  have e4: "foldl (\<lambda>r t. r[(if t < 2 then t else sgp p (VCPU_VM ! t) + 1) := pth (thr s ! t)]) (thr s) [0..<NT]
      = map (\<lambda>u. pth (thr s ! taui u)) [0..<NT]"
    by (rule foldl_perm[OF l(6) th])
  show ?thesis
    unfolding permute_def Let_def P_def sgp_def[symmetric] pip_def[symmetric] ptlb_def[symmetric] pmask_def[symmetric]
      pth_def[symmetric] e1 e2[OF l(2)] e2[OF l(3)] e2[OF l(4)] e3 e4 by (rule refl)
qed

section \<open>Lists of permutations\<close>

type_synonym vp = "(nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat)"

definition okq :: "vp \<Rightarrow> bool" where "okq q = (case q of (a, b, c, d) \<Rightarrow> vperm a b c d)"
definition Pq :: "vp \<Rightarrow> state \<Rightarrow> state" where "Pq q = (case q of (a, b, c, d) \<Rightarrow> vperm.P a b c d)"
definition Cq :: "vp \<Rightarrow> cmd \<Rightarrow> cmd" where "Cq q = (case q of (a, b, c, d) \<Rightarrow> vperm.pcmd a c)"

lemma Pq_facts:
  assumes "okq q"
  shows "inv_r s \<Longrightarrow> inv_r (Pq q s)" "wf s \<Longrightarrow> wf (Pq q s)" "wf s \<Longrightarrow> labels (Pq q s) = labels s"
    "gen (Pq q s) = gen s" "wf s \<Longrightarrow> ok (Pq q s) = ok s" "wf s \<Longrightarrow> rename f (Pq q s) = Pq q (rename f s)"
    "wf s \<Longrightarrow> dead (Pq q s) = Pq q (dead s)"
    "inv_r s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> rstep r (Pq q s) (Cq q cm) = map_option (Pq q) (rstep r s cm)"
    "cm \<in> set cmds \<Longrightarrow> Cq q cm \<in> set cmds" "wf s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> is_roll (Pq q s) (Cq q cm) = is_roll s cm"
proof -
  obtain a b c d where q: "q = (a, b, c, d)" by (cases q)
  interpret vperm a b c d using assms q by (simp add: okq_def)
  show "inv_r s \<Longrightarrow> inv_r (Pq q s)" using inv_r_P by (simp add: Pq_def q)
  show "wf s \<Longrightarrow> wf (Pq q s)" using wf_P by (simp add: Pq_def q)
  show "wf s \<Longrightarrow> labels (Pq q s) = labels s" using labels_P by (simp add: Pq_def q)
  show "gen (Pq q s) = gen s" by (simp add: Pq_def q)
  show "wf s \<Longrightarrow> ok (Pq q s) = ok s" using ok_P by (simp add: Pq_def q)
  show "wf s \<Longrightarrow> rename f (Pq q s) = Pq q (rename f s)" using rename_P by (simp add: Pq_def q)
  show "wf s \<Longrightarrow> dead (Pq q s) = Pq q (dead s)" using dead_P by (simp add: Pq_def q)
  show "inv_r s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> rstep r (Pq q s) (Cq q cm) = map_option (Pq q) (rstep r s cm)"
    using P_rstep by (simp add: Pq_def Cq_def q)
  show "cm \<in> set cmds \<Longrightarrow> Cq q cm \<in> set cmds" using pcmd_in by (simp add: Cq_def q)
  show "wf s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> is_roll (Pq q s) (Cq q cm) = is_roll s cm" using is_roll_P by (simp add: Pq_def Cq_def q)
qed

lemma okq_perm: "p \<in> set perms \<Longrightarrow> okq (sgp p, sgip p, pip sw, pip sw)"
  using vperm_perms by (simp add: okq_def)

lemma permute_Pq: "p \<in> set perms \<Longrightarrow> wf s \<Longrightarrow> permute s p sw = Pq (sgp p, sgip p, pip sw, pip sw) s"
  using permute_P by (simp add: Pq_def)

fun Ps :: "vp list \<Rightarrow> state \<Rightarrow> state" where "Ps [] s = s" | "Ps (q # qs) s = Pq q (Ps qs s)"
fun Cs :: "vp list \<Rightarrow> cmd \<Rightarrow> cmd" where "Cs [] c = c" | "Cs (q # qs) c = Cq q (Cs qs c)"

lemma Ps_wf: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> wf (Ps qs s)"
  by (induction qs) (auto simp: Pq_facts(2))

lemma Ps_inv: "\<forall>q \<in> set qs. okq q \<Longrightarrow> inv_r s \<Longrightarrow> inv_r (Ps qs s)"
  by (induction qs) (simp_all add: Pq_facts(1))

lemma Ps_labels: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> labels (Ps qs s) = labels s"
  by (induction qs) (simp_all add: Pq_facts(3) Ps_wf)

lemma Ps_gen: "\<forall>q \<in> set qs. okq q \<Longrightarrow> gen (Ps qs s) = gen s"
  by (induction qs) (simp_all add: Pq_facts(4))

lemma Ps_ok: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> ok (Ps qs s) = ok s"
  by (induction qs) (simp_all add: Pq_facts(5) Ps_wf)

lemma Ps_rename: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> rename f (Ps qs s) = Ps qs (rename f s)"
  by (induction qs) (simp_all add: Pq_facts(6) Ps_wf)

lemma Ps_dead: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> dead (Ps qs s) = Ps qs (dead s)"
  by (induction qs) (simp_all add: Pq_facts(7) Ps_wf)

lemma Ps_cmd: "\<forall>q \<in> set qs. okq q \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> Cs qs cm \<in> set cmds"
  by (induction qs) (simp_all add: Pq_facts(9))

lemma Ps_rstep: "\<forall>q \<in> set qs. okq q \<Longrightarrow> inv_r s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow>
    rstep r (Ps qs s) (Cs qs cm) = map_option (Ps qs) (rstep r s cm)"
proof (induction qs)
  case Nil then show ?case by (simp add: option.map_ident)
next
  case (Cons q qs)
  have q: "okq q" and qs: "\<forall>q \<in> set qs. okq q" using Cons.prems(1) by simp_all
  have i: "inv_r (Ps qs s)" using Ps_inv[OF qs Cons.prems(2)] .
  have c: "Cs qs cm \<in> set cmds" using Ps_cmd[OF qs Cons.prems(3)] .
  show ?case using Cons.IH[OF qs Cons.prems(2,3)] Pq_facts(8)[OF q i c] by (cases "rstep r s cm") simp_all
qed

lemma Ps_roll: "\<forall>q \<in> set qs. okq q \<Longrightarrow> wf s \<Longrightarrow> cm \<in> set cmds \<Longrightarrow> is_roll (Ps qs s) (Cs qs cm) = is_roll s cm"
proof (induction qs)
  case (Cons q qs)
  have q: "okq q" and qs: "\<forall>q \<in> set qs. okq q" using Cons.prems(1) by simp_all
  show ?case using Cons.IH[OF qs Cons.prems(2,3)] Pq_facts(10)[OF q Ps_wf[OF qs Cons.prems(2)] Ps_cmd[OF qs Cons.prems(3)]] by simp
qed simp

lemmas Ps_facts = Ps_inv Ps_labels Ps_gen Ps_ok Ps_rename Ps_dead Ps_rstep Ps_cmd Ps_roll

section \<open>The reduced model stands for the real one\<close>

text \<open>A real state s is related to a reduced state a if a is a renamed, permuted copy of a state x that
  differs from s only in values that are not read.\<close>
definition Rr :: "rules \<Rightarrow> state \<Rightarrow> state \<Rightarrow> bool" where
  "Rr r s a \<longleftrightarrow> inv_r s \<and> (\<exists>x f qs. (\<forall>q \<in> set qs. okq q) \<and> inv_r x \<and> sim r s x \<and> ren_ok f x
       \<and> (\<forall>l \<in> labels x. f l < 255) \<and> a = rename f (Ps qs x))"

lemma Rr_init: "Rr r init init"
proof -
  have "labels init = {0, 1}" by (auto simp: labels_def vms_def init_def ZERO_def INVALID_def NVM_def NCPU_def NT_def thr0_def)
  then show ?thesis unfolding Rr_def
    by (intro conjI inv_r_init exI[of _ init] exI[of _ id] exI[of _ "[]"]) (auto simp: ren_ok_def)
qed

lemma Rr_ok: "Rr r s a \<Longrightarrow> ok a \<Longrightarrow> ok s"
proof -
  assume R: "Rr r s a" and oa: "ok a"
  obtain x f qs where q: "\<forall>q \<in> set qs. okq q" and ix: "inv_r x" and sx: "sim r s x" and f: "ren_ok f x"
    and a: "a = rename f (Ps qs x)" using R by (auto simp: Rr_def)
  have wx: "wf x" using ix by (simp add: inv_r_def)
  have "ren_ok f (Ps qs x)" using f Ps_facts(2)[OF q wx] by (simp add: ren_ok_def)
  then have "ok (Ps qs x)" using oa ok_rename[OF Ps_wf[OF q wx]] a by simp
  then show ?thesis using Ps_facts(4)[OF q wx] sim_ok[OF sx] by simp
qed

lemma Rr_step:
  assumes R: "Rr r s a" and c: "c \<in> set cmds" and st: "rstep r s c = Some t"
  shows "\<exists>c' \<in> set cmds. \<exists>t'. step r a c' = Some t' \<and> Rr r t t'"
proof -
  obtain x f qs where q: "\<forall>q \<in> set qs. okq q" and ix: "inv_r x" and sx: "sim r s x" and f: "ren_ok f x"
    and f255: "\<forall>l \<in> labels x. f l < 255" and a: "a = rename f (Ps qs x)" and iss: "inv_r s"
    using R by (auto simp: Rr_def)
  obtain y where sty: "rstep r x c = Some y" and ty: "sim r t y" using sim_step[OF iss ix sx c st] by blast
  have it: "inv_r t" using inv_r_step[OF iss c st] .
  have iy: "inv_r y" using inv_r_step[OF ix c sty] .
  have wx: "wf x" and wy: "wf y" using ix iy by (simp_all add: inv_r_def)
  let ?Q = "Ps qs" and ?c = "Cs qs c"
  have c': "?c \<in> set cmds" using Ps_facts(8)[OF q c] .
  have wq: "wf (?Q x)" using Ps_wf[OF q wx] .
  have rq: "rstep r (?Q x) ?c = Some (?Q y)" using Ps_facts(7)[OF q ix c] sty by simp
  have lq: "labels (?Q x) = labels x" using Ps_facts(2)[OF q wx] .
  have fq: "ren_ok f (?Q x)" using f lq by (simp add: ren_ok_def)
  obtain f' where z: "step0 r a ?c = Some (rename f' (?Q y))" and f': "ren_ok f' y"
  proof (cases "is_roll x c")
    case False
    have "\<not> is_roll (?Q x) ?c" using False Ps_facts(9)[OF q wx c] by simp
    then have "step0 r a ?c = Some (rename f (?Q y))" unfolding a using rename_step0[OF wq fq c'] rq by simp
    moreover have "ren_ok f y" using ren_ok_mono[OF f labels_step[OF wx c False sty]] .
    ultimately show ?thesis using that by blast
  next
    case True
    have ro: "is_roll (?Q x) ?c" using True Ps_facts(9)[OF q wx c] by simp
    have g: "gen x + 1 \<notin> labels x" using gen_fresh[OF ix] .
    have "step0 r a ?c = Some (rename (f(gen x + 1 := 255)) (?Q y))"
      unfolding a using rename_roll[OF wq c' ro] g lq rq Ps_facts(3)[OF q] by simp
    moreover have "ren_ok (f(gen x + 1 := 255)) y"
      using ren_ok_roll[OF f f255 g _ labels_roll[OF wx c True sty]] gen_ge1[OF ix] by simp
    ultimately show ?thesis using that by blast
  qed
  have f01: "f' 0 = 0" "f' 1 = 1" using f' by (simp_all add: ren_ok_def)
  define z where "z = rename f' (?Q y)"
  have wd: "wf (dead y)" using wf_dead[OF wy] .
  have dz: "dead z = rename f' (?Q (dead y))"
    unfolding z_def using dead_rename[of f' "Ps qs y", OF f01(1) Ps_wf[OF q wy]] Ps_facts(6)[OF q wy] by simp
  have wdz: "wf (dead z)" unfolding dz using wf_rename Ps_wf[OF q wd] by blast
  obtain qs' where q': "\<forall>q \<in> set qs'. okq q" and cz: "canon r z = canon_gen (rename f' (Ps qs' (dead y)))"
  proof -
    consider "canon r z = canon_gen (dead z)" | p sw where "p \<in> set perms" "canon r z = canon_gen (permute (dead z) p sw)"
      using canon_cases[of r z] by blast
    then show ?thesis
    proof cases
      case 1 then show ?thesis using that[OF q] dz by simp
    next
      case 2
      let ?q = "(sgp p, sgip p, pip sw, pip sw)"
      have oq: "okq ?q" using okq_perm[OF 2(1)] .
      have "permute (dead z) p sw = Pq ?q (dead z)" using permute_Pq[OF 2(1) wdz] .
      also have "\<dots> = rename f' (Ps (?q # qs) (dead y))" unfolding dz using Pq_facts(6)[OF oq Ps_wf[OF q wd]] by simp
      finally show ?thesis using that[of "?q # qs"] q oq 2(2) by simp
    qed
  qed
  let ?W = "Ps qs' (dead y)" let ?X = "rename f' ?W"
  have wW: "wf ?W" using Ps_wf[OF q' wd] .
  have wX: "wf ?X" using wf_rename[OF wW] .
  have lX: "labels ?X = f' ` labels (dead y)" using labels_rename[OF f01] Ps_facts(2)[OF q' wd] by simp
  have cz': "canon r z = rename (cg ?X \<circ> f') ?W" using cz canon_gen_rename[of ?X] rename_comp by simp
  have ld: "labels (dead y) \<subseteq> labels y" using labels_dead[OF wy] .
  have fd: "ren_ok (cg ?X \<circ> f') (dead y)" using ren_ok_comp[OF cg_ok(1)[OF wX] ren_ok_mono[OF f' ld]] lX by simp
  have f2: "\<forall>l \<in> labels (dead y). (cg ?X \<circ> f') l < 255" using cg_ok(2)[OF wX] lX by simp
  have "Rr r t (canon r z)" unfolding Rr_def
    using it q' inv_r_dead[OF iy] sim_trans[OF ty sim_dead[OF wy]] fd f2 cz' by blast
  moreover have "step r a ?c = Some (canon r z)" using z by (simp add: step_def z_def)
  ultimately show ?thesis using c' by blast
qed

text \<open>The main result: an accepted list for the reduced model (the model the GPU sweeps) proves that
  every reachable state of the real model is good. The reductions are proven, not argued.\<close>
theorem vmid_real_sound:
  assumes "0 < n" "\<forall>i < n. Vmid.inv r n i ks" and "s \<in> reach init cmds (rstep r)"
  shows "ok s"
proof (rule reduce_inv_check[where R = "Rr r" and init' = init and cmds' = cmds and step' = "step r" and good' = ok])
  show "\<forall>i < n. inv_check init cmds (step r) dec enc ok n i ks" using assms(2) by (simp add: Vmid.inv_def)
qed (use assms Rr_init Rr_ok Rr_step in auto)

end
