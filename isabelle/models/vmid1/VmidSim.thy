(* The reductions of the VMID model, proven (Vmid.thy).

   Vmid.thy is the model the search and the checker use. It is reduced: generations are labels,
   renamed after every step, and a rollover takes the label 255 before the renaming; values that
   are no longer read are reset; with sym, VMs 1..3 and the two CPUs are put in a standard order.
   This theory defines the real model, in which a rollover takes the next generation, as the code
   does, and nothing is renamed or reset. It proves that the reduced model stands for it
   (Reduce.thy), so that the checker's result holds for the real model. *)

theory VmidSim
  imports Models.Vmid Models.Reduce
begin

declare map_update [simp]

section \<open>The real model\<close>

definition is_roll :: "state \<Rightarrow> cmd \<Rightarrow> bool" where
  "is_roll s c \<longleftrightarrow> (\<exists>t. c = Next t \<and> cpu (thr s ! t) \<noteq> None \<and> tpc (thr s ! t) = RollGen)"

text \<open>As step0, except that a rollover takes the next generation.\<close>
definition rstep :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "rstep r s c = (case c of Next t \<Rightarrow>
       (if cpu (thr s ! t) \<noteq> None \<and> tpc (thr s ! t) = RollGen
        then Some (set_pc (s\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0)) else step0 r s c)
     | _ \<Rightarrow> step0 r s c)"

section \<open>Renaming generations\<close>

definition rv :: "(nat \<Rightarrow> nat) \<Rightarrow> vmid \<Rightarrow> vmid" where "rv f v = v\<lparr>vg := f (vg v)\<rparr>"

definition rth :: "(nat \<Rightarrow> nat) \<Rightarrow> thr_r \<Rightarrow> thr_r" where
  "rth f x = x\<lparr>tv := rv f (tv x), told := rv f (told x)\<rparr>"

definition rename :: "(nat \<Rightarrow> nat) \<Rightarrow> state \<Rightarrow> state" where
  "rename f s = s\<lparr>gen := f (gen s), ids := map (rv f) (ids s), active := map (rv f) (active s),
     reserved := map (rv f) (reserved s), vttbr := map (rv f) (vttbr s), thr := map (rth f) (thr s)\<rparr>"

definition vms :: "state \<Rightarrow> vmid set" where
  "vms s = set (ids s) \<union> set (active s) \<union> set (reserved s) \<union> set (vttbr s) \<union> tv ` set (thr s)
     \<union> told ` set (thr s) \<union> {ZERO, INVALID}"

definition labels :: "state \<Rightarrow> nat set" where "labels s = insert (gen s) (vg ` vms s)"

text \<open>A renaming keeps 0 and 1 (ZERO and INVALID), sends other labels to other labels, and is one to
  one on the labels in use.\<close>
definition ren_ok :: "(nat \<Rightarrow> nat) \<Rightarrow> state \<Rightarrow> bool" where
  "ren_ok f s \<longleftrightarrow> f 0 = 0 \<and> f 1 = 1 \<and> (\<forall>g. 2 \<le> g \<longrightarrow> 2 \<le> f g) \<and> inj_on f (labels s)"

lemma rv_simps [simp]: "vg (rv f v) = f (vg v)" "vi (rv f v) = vi v"
  by (simp_all add: rv_def)

lemma rth_simps [simp]: "cpu (rth f x) = cpu x" "tpc (rth f x) = tpc x" "tv (rth f x) = rv f (tv x)"
  "told (rth f x) = rv f (told x)" "updated (rth f x) = updated x"
  by (simp_all add: rth_def)

lemma rename_simps [simp]: "gen (rename f s) = f (gen s)" "ids (rename f s) = map (rv f) (ids s)"
  "active (rename f s) = map (rv f) (active s)" "reserved (rename f s) = map (rv f) (reserved s)"
  "vttbr (rename f s) = map (rv f) (vttbr s)" "thr (rename f s) = map (rth f) (thr s)"
  "bitmap (rename f s) = bitmap s" "cur_idx (rename f s) = cur_idx s" "locked (rename f s) = locked s"
  "tlb (rename f s) = tlb s" "zero_flag (rename f s) = zero_flag s" "stale (rename f s) = stale s"
  "shared (rename f s) = shared s"
  by (simp_all add: rename_def)

lemma rv_eq_iff:
  assumes "inj_on f L" "vg a \<in> L" "vg b \<in> L"
  shows "rv f a = rv f b \<longleftrightarrow> a = b"
  using assms by (cases a, cases b) (auto simp: rv_def inj_on_def)

lemma rv_ZERO:
  assumes "f 0 = 0" "\<forall>g. 2 \<le> g \<longrightarrow> 2 \<le> f g" "f 1 = 1"
  shows "rv f v = ZERO \<longleftrightarrow> v = ZERO"
proof -
  have fz: "f g = 0 \<longleftrightarrow> g = 0" for g
  proof (cases "2 \<le> g")
    case True then show ?thesis using assms(2) by fastforce
  next
    case False then have "g = 0 \<or> g = 1" by auto
    then show ?thesis using assms(1,3) by auto
  qed
  show ?thesis using fz by (cases v) (simp add: rv_def ZERO_def)
qed

lemma rv_consts [simp]: "f 0 = 0 \<Longrightarrow> rv f ZERO = ZERO" "f 1 = 1 \<Longrightarrow> rv f INVALID = INVALID"
  by (simp_all add: rv_def ZERO_def INVALID_def)

lemma rth_thr0 [simp]: "f 0 = 0 \<Longrightarrow> rth f thr0 = thr0"
  by (simp add: rth_def thr0_def)

lemma rth_upd [simp]: "rth f (x\<lparr>tpc := p\<rparr>) = (rth f x)\<lparr>tpc := p\<rparr>" "rth f (x\<lparr>cpu := c\<rparr>) = (rth f x)\<lparr>cpu := c\<rparr>"
  "rth f (x\<lparr>tv := v\<rparr>) = (rth f x)\<lparr>tv := rv f v\<rparr>" "rth f (x\<lparr>told := v\<rparr>) = (rth f x)\<lparr>told := rv f v\<rparr>"
  "rth f (x\<lparr>updated := b\<rparr>) = (rth f x)\<lparr>updated := b\<rparr>"
  by (simp_all add: rth_def)

lemma rename_upd [simp]: "rename f (s\<lparr>gen := g\<rparr>) = (rename f s)\<lparr>gen := f g\<rparr>"
  "rename f (s\<lparr>ids := xs\<rparr>) = (rename f s)\<lparr>ids := map (rv f) xs\<rparr>"
  "rename f (s\<lparr>active := xs\<rparr>) = (rename f s)\<lparr>active := map (rv f) xs\<rparr>"
  "rename f (s\<lparr>reserved := xs\<rparr>) = (rename f s)\<lparr>reserved := map (rv f) xs\<rparr>"
  "rename f (s\<lparr>vttbr := xs\<rparr>) = (rename f s)\<lparr>vttbr := map (rv f) xs\<rparr>"
  "rename f (s\<lparr>thr := ts\<rparr>) = (rename f s)\<lparr>thr := map (rth f) ts\<rparr>"
  "rename f (s\<lparr>bitmap := m\<rparr>) = (rename f s)\<lparr>bitmap := m\<rparr>"
  "rename f (s\<lparr>cur_idx := i\<rparr>) = (rename f s)\<lparr>cur_idx := i\<rparr>"
  "rename f (s\<lparr>locked := b\<rparr>) = (rename f s)\<lparr>locked := b\<rparr>"
  "rename f (s\<lparr>tlb := ns\<rparr>) = (rename f s)\<lparr>tlb := ns\<rparr>"
  "rename f (s\<lparr>zero_flag := b\<rparr>) = (rename f s)\<lparr>zero_flag := b\<rparr>"
  "rename f (s\<lparr>stale := b\<rparr>) = (rename f s)\<lparr>stale := b\<rparr>"
  "rename f (s\<lparr>shared := b\<rparr>) = (rename f s)\<lparr>shared := b\<rparr>"
  by (simp_all add: rename_def)

section \<open>The shape of states\<close>

definition wf :: "state \<Rightarrow> bool" where
  "wf s \<longleftrightarrow> length (ids s) = 4 \<and> length (active s) = 2 \<and> length (reserved s) = 2 \<and> length (vttbr s) = 2
     \<and> length (tlb s) = 2 \<and> length (thr s) = 5 \<and> (\<forall>x \<in> set (thr s). \<forall>c. cpu x = Some c \<longrightarrow> c < 2)"

lemma cmds_cases:
  assumes "c \<in> set cmds"
  obtains t k where "t < 5" "k < 2" "c = SchedIn t k" | t where "t < 5" "c = Preempt t"
    | t where "t < 5" "c = Next t" | t where "t < 5" "c = Fill t" | t k where "t < 5" "k < 2" "c = Flush t k"
  using assms by (auto simp: cmds_def NT_def NCPU_def)

lemma t5: "t < 5 \<Longrightarrow> t = 0 \<or> t = 1 \<or> t = 2 \<or> t = 3 \<or> t = (4::nat)"
  by presburger

lemma vm_of_lt: "t < 5 \<Longrightarrow> vm_of t < 4"
  by (drule t5) (auto simp: vm_of_def VCPU_VM_def)

text \<open>Every VMID of a state carries a label of the state.\<close>
lemma lab [simp]:
  "gen s \<in> labels s"
  "x \<in> set (ids s) \<Longrightarrow> vg x \<in> labels s" "x \<in> set (active s) \<Longrightarrow> vg x \<in> labels s"
  "x \<in> set (reserved s) \<Longrightarrow> vg x \<in> labels s" "x \<in> set (vttbr s) \<Longrightarrow> vg x \<in> labels s"
  "y \<in> set (thr s) \<Longrightarrow> vg (tv y) \<in> labels s" "y \<in> set (thr s) \<Longrightarrow> vg (told y) \<in> labels s"
  "0 \<in> labels s" "1 \<in> labels s"
  by (auto simp: labels_def vms_def ZERO_def INVALID_def)

lemma lab_nth [simp]:
  "i < length (ids s) \<Longrightarrow> vg (ids s ! i) \<in> labels s" "i < length (active s) \<Longrightarrow> vg (active s ! i) \<in> labels s"
  "i < length (reserved s) \<Longrightarrow> vg (reserved s ! i) \<in> labels s" "i < length (vttbr s) \<Longrightarrow> vg (vttbr s ! i) \<in> labels s"
  "i < length (thr s) \<Longrightarrow> vg (tv (thr s ! i)) \<in> labels s" "i < length (thr s) \<Longrightarrow> vg (told (thr s ! i)) \<in> labels s"
  by (auto intro: lab nth_mem)


lemma dflt_cpu:
  assumes "wf s" "u < 5" shows "dflt 0 (cpu (thr s ! u)) < 2"
proof (cases "cpu (thr s ! u)")
  case (Some k)
  have "thr s ! u \<in> set (thr s)" using assms by (simp add: wf_def)
  then show ?thesis using assms Some by (auto simp: wf_def dflt_def)
qed (simp add: dflt_def)

lemma vi_vttbr: "wf s \<Longrightarrow> u < 5 \<Longrightarrow> vi (map (rv f) (vttbr s) ! dflt 0 (cpu (thr s ! u))) = vi (vttbr s ! dflt 0 (cpu (thr s ! u)))"
  using dflt_cpu[of s u] by (simp add: wf_def)

lemma run_guest_rename:
  assumes "wf s" "t < 5" shows "run_guest (rename f s) t = rename f (run_guest s t)"
  using assms vi_vttbr[OF assms] dflt_cpu[OF assms] by (simp add: run_guest_def Let_def wf_def)

lemma set5: "set [0..<NT] = {0, 1, 2, 3, 4}"
  by (simp add: NT_def eval_nat_numeral insert_commute)

lemma wf_set_thr: "wf s \<Longrightarrow> t < 5 \<Longrightarrow> cpu x = cpu (thr s ! t) \<Longrightarrow> wf (set_thr s t x)"
  unfolding wf_def set_thr_def
  by (auto dest!: set_update_subset_insert[THEN subsetD]) (metis nth_mem)

lemma enter_rename:
  assumes w: "wf s" and t: "t < 5" and c: "c < 2" shows "enter (rename f s) t c = rename f (enter s t c)"
proof -
  define s1 where "s1 = set_pc s t Guest"
  have w1: "wf s1" unfolding s1_def set_pc_def using w t by (simp add: wf_set_thr)
  have l1: "length (thr s1) = 5" "length (vttbr s1) = 2" using w1 by (simp_all add: wf_def)
  have r1: "set_pc (rename f s) t Guest = rename f s1" using w t by (simp add: s1_def set_pc_def set_thr_def wf_def)
  let ?P = "\<lambda>s1 u. u \<noteq> t \<and> tpc (thr s1 ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1 ! dflt 0 (cpu (thr s1 ! u))) = vi (vttbr s1 ! c)"
  have pu: "?P (rename f s1) u = ?P s1 u" if "u < 5" for u
    using that vi_vttbr[OF w1 that, of f] l1 c by simp
  have sh: "(\<exists>u \<in> set [0..<NT]. ?P (rename f s1) u) = (\<exists>u \<in> set [0..<NT]. ?P s1 u)"
    unfolding set5 using pu[of 0] pu[of 1] pu[of 2] pu[of 3] pu[of 4] by simp
  have w2: "wf (s1\<lparr>shared := b\<rparr>)" for b using w1 by (simp add: wf_def)
  define X where "X = (\<exists>u \<in> set [0..<NT]. ?P s1 u)"
  have e1: "enter (rename f s) t c = run_guest ((rename f s1)\<lparr>shared := shared s1 \<or> X\<rparr>) t"
    unfolding enter_def Let_def r1 sh X_def by simp
  have e2: "enter s t c = run_guest (s1\<lparr>shared := shared s1 \<or> X\<rparr>) t"
    unfolding enter_def Let_def s1_def X_def by simp
  have e3: "(rename f s1)\<lparr>shared := b\<rparr> = rename f (s1\<lparr>shared := b\<rparr>)" for b by simp
  show ?thesis unfolding e1 e2 e3 by (rule run_guest_rename[OF w2 t])
qed

lemma alloc_rename:
  assumes "wf s" "vm < 4"
  shows "alloc_from (rename f s) vm from = map_option (\<lambda>(s', v). (rename f s', rv f v)) (alloc_from s vm from)"
  using assms by (cases "find (\<lambda>i. \<not> has (bitmap s) i) [from..<NIDX]") (simp_all add: alloc_from_def wf_def rv_def Let_def)

lemma alloc_thr: "alloc_from s vm from = Some (a, b) \<Longrightarrow> thr a = thr s"
  by (auto simp: alloc_from_def Let_def)

lemma map_repl_rename:
  assumes "inj_on f L" "\<forall>x \<in> set xs. vg x \<in> L" "vg v \<in> L"
  shows "map (\<lambda>x. if x = rv f v then rv f nv else x) (map (rv f) xs) = map (rv f) (map (\<lambda>x. if x = v then nv else x) xs)"
  using assms by (induction xs) (auto simp: rv_eq_iff)

lemma set2: "set [0..<NCPU] = {0, 1}"
  by (simp add: NCPU_def eval_nat_numeral insert_commute)

section \<open>Renaming commutes with the step\<close>


lemma rename_step0:
  assumes w: "wf s" and f: "ren_ok f s" and c: "c \<in> set cmds" and nr: "\<not> is_roll s c"
  shows "step0 r (rename f s) c = map_option (rename f) (rstep r s c)"
proof -
  have f0: "f 0 = 0" and f1: "f 1 = 1" and f2: "\<forall>g. 2 \<le> g \<longrightarrow> 2 \<le> f g" and inj: "inj_on f (labels s)"
    using f by (auto simp: ren_ok_def)
  have eqf [simp]: "a \<in> labels s \<Longrightarrow> b \<in> labels s \<Longrightarrow> f a = f b \<longleftrightarrow> a = b" for a b
    using inj by (meson inj_on_eq_iff)
  have eqv [simp]: "vg a \<in> labels s \<Longrightarrow> vg b \<in> labels s \<Longrightarrow> rv f a = rv f b \<longleftrightarrow> a = b" for a b
    using inj by (rule rv_eq_iff)
  have z [simp]: "rv f v = ZERO \<longleftrightarrow> v = ZERO" for v using rv_ZERO[OF f0 f2 f1] .
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    "length (tlb s) = 2" "length (thr s) = 5" using w by (simp_all add: wf_def)
  have cpus: "\<And>t k. t < 5 \<Longrightarrow> cpu (thr s ! t) = Some k \<Longrightarrow> k < 2"
    using w l by (auto simp: wf_def)
  from c show ?thesis
  proof (cases rule: cmds_cases)
    case (1 t k) then show ?thesis
      using l f0 f1 by (auto simp: rstep_def set_thr_def vm_of_lt NCPU_def Let_def)
  next
    case (2 t) then show ?thesis
      using l f0 f1 by (auto simp: rstep_def set_thr_def dflt_def Let_def split: option.splits)
  next
    case (4 t) show ?thesis
    proof (cases "cpu (thr s ! t)")
      case None then show ?thesis using 4 l f0 f1 by (auto simp: rstep_def run_guest_def dflt_def Let_def)
    next
      case (Some k) then have "k < 2" using cpus 4 by blast
      then show ?thesis using 4 Some l f0 f1 by (auto simp: rstep_def run_guest_def dflt_def Let_def)
    qed
  next
    case (5 t k) then show ?thesis
      using l f0 f1 by (auto simp: rstep_def set_pc_def set_thr_def Let_def split: pc.splits)
  next
    case (3 t)
    show ?thesis
    proof (cases "cpu (thr s ! t)")
      case None then show ?thesis using 3 l by (simp add: rstep_def)
    next
      case (Some k)
      have k: "k < 2" using cpus 3 Some by blast
      have vm: "vm_of t < 4" using 3 by (simp add: vm_of_lt)
      have nr': "tpc (thr s ! t) \<noteq> RollGen" using nr 3 Some by (auto simp: is_roll_def)
      show ?thesis
      proof (cases "tpc (thr s ! t)")
        case Off then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case Loaded then show ?thesis using 3 Some k vm nr' l f0 f1 enter_rename[OF w 3(1) k] by (simp add: rstep_def next_step_def set_pc_def set_thr_def)
      next
        case ReadId then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case ReadActive then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case Check then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case Cmpxchg then show ?thesis using 3 Some k vm nr' l f0 f1 w by (simp add: rstep_def next_step_def set_pc_def set_thr_def Let_def)
      next
        case Lock then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case Reread then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case NewVmid
        let ?th = "thr s ! t" and ?vm = "vm_of t"
        define s0 where "s0 = set_thr s t (?th\<lparr>updated := True\<rparr>)"
        define v where "v = ids s0 ! ?vm"
        define nv where "nv = \<lparr>vg = gen s0, vi = vi v\<rparr>"
        define hit where "hit = (\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v)"
        define s1 where "s1 = s0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr>"
        have w0: "wf s0" unfolding s0_def using w 3 by (simp add: wf_set_thr)
        have w1: "wf s1" using w0 by (simp add: s1_def wf_def)
        have r0: "set_thr (rename f s) t (rth f ?th\<lparr>updated := True\<rparr>) = rename f s0"
          using l 3 by (simp add: s0_def set_thr_def)
        have lv: "vg v \<in> labels s" using l vm by (simp add: v_def s0_def set_thr_def)
        have rv': "ids (rename f s0) ! ?vm = rv f v" using l vm by (simp add: v_def s0_def set_thr_def)
        have rnv: "\<lparr>vg = gen (rename f s0), vi = vi (rv f v)\<rparr> = rv f nv"
          by (simp add: nv_def rv_def s0_def set_thr_def)
        have res: "reserved s0 = reserved s" by (simp add: s0_def set_thr_def)
        have rhit: "(\<exists>k \<in> set [0..<NCPU]. reserved (rename f s0) ! k = rv f v) = hit"
          unfolding hit_def set2 using l lv by (simp add: res)
        have rs1: "(rename f s0)\<lparr>reserved := map (\<lambda>x. if x = rv f v then rv f nv else x) (reserved (rename f s0))\<rparr> = rename f s1"
          using map_repl_rename[OF inj _ lv, of "reserved s" nv] by (simp add: s1_def res)
        have bm: "bitmap (rename f s0) = bitmap s0" "cur_idx (rename f s0) = cur_idx s0" by simp_all
        have lt: "length (thr s0) = 5" "length (ids s0) = 4" using w0 by (simp_all add: wf_def)
        have lt1: "length (thr s1) = 5" "length (ids s1) = 4" using w1 by (simp_all add: wf_def)
        have ns: "next_step r s t k = (if v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap s0) (vi v)) then
              Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>) t
                            ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
            else (let s2 = (if v \<noteq> ZERO then s1 else s0) in
              case alloc_from s2 ?vm (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
          unfolding s1_def hit_def nv_def v_def s0_def using NewVmid by (simp add: next_step_def Let_def)
        have r0': "set_thr (rename f s) t ((thr (rename f s) ! t)\<lparr>updated := True\<rparr>) = rename f s0"
          using l 3 by (simp add: s0_def set_thr_def)
        have nv': "tpc (thr (rename f s) ! t) = NewVmid" using NewVmid l 3 by simp
        have ns': "next_step r (rename f s) t k = (if rv f v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap (rename f s0)) (vi (rv f v))) then
              Some (set_thr ((rename f s1)\<lparr>bitmap := add (bitmap (rename f s1)) (vi (rv f v)), ids := (ids (rename f s1))[?vm := rv f nv]\<rparr>) t
                            ((thr (rename f s1) ! t)\<lparr>tv := rv f nv, tpc := SetActive\<rparr>))
            else (let s2 = (if rv f v \<noteq> ZERO then rename f s1 else rename f s0) in
              case alloc_from s2 ?vm (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
          unfolding next_step_def Let_def r0' rv' rnv rhit rs1 nv' pc.case by (rule refl)
        show ?thesis
        proof (cases "v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap s0) (vi v))")
          case True then show ?thesis
            using 3 Some nr' lt1 l unfolding rstep_def by (simp add: ns ns' set_thr_def)
        next
          case False
          let ?s2 = "if v \<noteq> ZERO then s1 else s0"
          have w2: "wf ?s2" using w0 w1 by simp
          have r2: "(if rv f v \<noteq> ZERO then rename f s1 else rename f s0) = rename f ?s2" by simp
          have ci: "cur_idx (rename f ?s2) = cur_idx ?s2" by simp
          have g: "rstep r s c = next_step r s t k" "step0 r (rename f s) c = next_step r (rename f s) t k"
            using 3 Some nr' l by (simp_all add: rstep_def)
          show ?thesis using False lt lt1 3
            unfolding g ns ns' Let_def r2 ci alloc_rename[OF w2 vm]
            by (cases "alloc_from ?s2 ?vm (cur_idx ?s2)")
               (auto simp: set_thr_def set_pc_def alloc_thr w2[unfolded wf_def])
        qed
      next
        case RollGen then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case (RollFlush m) then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case RollTlbi
        have w': "wf (s\<lparr>tlb := replicate NCPU 0\<rparr>)" using w by (simp add: wf_def NCPU_def)
        show ?thesis using RollTlbi using 3 Some k vm nr' l f0 f1 w alloc_rename[OF w vm] alloc_rename[OF w' vm]
          by (auto simp: rstep_def next_step_def set_pc_def set_thr_def Let_def alloc_thr split: option.splits)
      next
        case SetActive then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      next
        case LoadVttbr
        have w': "wf (s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr>)" using w by (simp add: wf_def)
        show ?thesis using LoadVttbr using 3 Some k vm nr' l f0 f1 w enter_rename[OF w 3(1) k] enter_rename[OF w' 3(1) k]
          by (simp add: rstep_def next_step_def set_pc_def set_thr_def Let_def)
      next
        case Guest then show ?thesis using 3 Some k vm nr' l f0 f1 by (auto simp: rstep_def next_step_def set_pc_def set_thr_def enter_def
          run_guest_def alloc_from_def Let_def dflt_def NCPU_def NT_def cong: map_cong split: option.splits)
      qed
    qed
  qed
qed


section \<open>The rollover\<close>

lemma rename_set_pc: "t < length (thr s) \<Longrightarrow> rename f (set_pc s t p) = set_pc (rename f s) t p"
  by (simp add: set_pc_def set_thr_def)

lemma rename_set_thr: "t < length (thr s) \<Longrightarrow> rename f (set_thr s t x) = set_thr (rename f s) t (rth f x)"
  by (simp add: set_thr_def)

lemma rename_cong:
  assumes "\<forall>l \<in> labels s. f l = g l" shows "rename f s = rename g s"
proof -
  have v: "x \<in> vms s \<Longrightarrow> rv f x = rv g x" for x using assms by (simp add: rv_def labels_def)
  have t: "x \<in> set (thr s) \<Longrightarrow> rth f x = rth g x" for x using v by (simp add: rth_def vms_def)
  have "map (rv f) xs = map (rv g) xs" if "set xs \<subseteq> vms s" for xs using that v by (auto intro: map_cong)
  then show ?thesis using assms t
    by (simp add: rename_def labels_def vms_def cong: map_cong)
qed

text \<open>The reduced model gives the new generation the label 255 at once; the real one takes the next
  number. Renaming the new number to 255 matches the two, if it is not in use yet.\<close>
lemma rename_roll:
  assumes w: "wf s" and c: "c \<in> set cmds" and roll: "is_roll s c" and fresh: "gen s + 1 \<notin> labels s"
  shows "step0 r (rename f s) c = map_option (rename (f(gen s + 1 := 255))) (rstep r s c)"
proof -
  obtain t k where t: "c = Next t" "cpu (thr s ! t) = Some k" "tpc (thr s ! t) = RollGen"
    using roll by (auto simp: is_roll_def)
  have t5: "t < 5" using c t(1) by (cases rule: cmds_cases) auto
  have l: "length (thr s) = 5" using w by (simp add: wf_def)
  have e: "rename (f(gen s + 1 := 255)) s = rename f s"
    by (rule rename_cong) (use fresh in auto)
  have "rename (f(gen s + 1 := 255)) (set_pc (s\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0))
      = set_pc ((rename (f(gen s + 1 := 255)) s)\<lparr>gen := 255, bitmap := 0\<rparr>) t (RollFlush 0)"
    using l t5 by (simp add: rename_set_pc)
  also have "\<dots> = set_pc ((rename f s)\<lparr>gen := 255, bitmap := 0\<rparr>) t (RollFlush 0)" by (simp only: e)
  finally show ?thesis using t l t5 by (simp add: rstep_def next_step_def)
qed

section \<open>The renaming of the reduced model\<close>

text \<open>canon_gen renames the labels in order of appearance: it is a renaming as above.\<close>
definition gsl :: "state \<Rightarrow> nat list" where
  "gsl s = [gen s] @ map vg (ids s) @ map vg (active s) @ map vg (reserved s) @ map vg (vttbr s)
         @ concat (map (\<lambda>x. [vg (tv x), vg (told x)]) (thr s))"
definition fsl :: "state \<Rightarrow> nat list" where "fsl s = rev (remdups (rev (filter (\<lambda>g. 2 \<le> g) (gsl s))))"
definition cg :: "state \<Rightarrow> nat \<Rightarrow> nat" where "cg s g = (if g < 2 then g else 2 + idx (fsl s) g)"

lemma canon_gen_rename: "canon_gen s = rename (cg s) s"
  by (simp add: canon_gen_def cg_def fsl_def gsl_def rename_def rv_def rth_def Let_def)

lemma idx_inj: "a \<in> set xs \<Longrightarrow> b \<in> set xs \<Longrightarrow> idx xs a = idx xs b \<Longrightarrow> a = b"
  by (induction xs) (auto split: if_splits)

lemma idx_lt: "a \<in> set xs \<Longrightarrow> idx xs a < length xs"
  by (induction xs) auto

lemma cg_ok:
  assumes w: "wf s"
  shows "ren_ok (cg s) s" and "\<forall>l \<in> labels s. cg s l < 255"
proof -
  define gs where "gs = gsl s"
  define fs where "fs = fsl s"
  have cg: "cg s = (\<lambda>g. if g < 2 then g else 2 + idx fs g)" by (simp add: cg_def fs_def fun_eq_iff)
  have m: "map (length \<circ> (\<lambda>x. [vg (tv x), vg (told x)])) xs = replicate (length xs) 2" for xs :: "thr_r list"
    by (induction xs) auto
  have lg: "length gs = 21" using w by (simp add: gs_def gsl_def wf_def length_concat m sum_list_replicate)
  have sfs: "set fs = {g \<in> set gs. 2 \<le> g}" by (auto simp: fs_def fsl_def gs_def)
  have lfs: "length fs \<le> 21"
    using lg length_remdups_leq[of "rev (filter (\<lambda>g. 2 \<le> g) gs)"] length_filter_le[of "\<lambda>g. 2 \<le> g" gs]
    by (simp add: fs_def fsl_def gs_def[symmetric])
  have ins: "l \<in> labels s \<Longrightarrow> 2 \<le> l \<Longrightarrow> l \<in> set fs" for l
    by (auto simp: sfs labels_def vms_def gs_def gsl_def ZERO_def INVALID_def)
  show "ren_ok (cg s) s"
  proof -
    have "inj_on (cg s) (labels s)"
    proof (rule inj_onI)
      fix x y assume x: "x \<in> labels s" and y: "y \<in> labels s" and e: "cg s x = cg s y"
      show "x = y"
      proof (cases "x < 2 \<or> y < 2")
        case True then show ?thesis using e unfolding cg by (auto split: if_splits)
      next
        case False
        then have "idx fs x = idx fs y" using e unfolding cg by simp
        then show ?thesis using False x y ins idx_inj by (meson not_less)
      qed
    qed
    then show ?thesis unfolding ren_ok_def by (simp add: cg)
  qed
  show "\<forall>l \<in> labels s. cg s l < 255"
  proof
    fix l assume l: "l \<in> labels s"
    show "cg s l < 255"
    proof (cases "l < 2")
      case False
      then have "idx fs l < 21" using ins[OF l] idx_lt lfs by (meson le_less_trans not_less)
      then show ?thesis using False unfolding cg by simp
    qed (simp add: cg)
  qed
qed


section \<open>An invariant of the real model\<close>

definition vok :: "nat \<Rightarrow> vmid \<Rightarrow> bool" where "vok g v \<longleftrightarrow> vg v \<le> g \<and> vi v < NIDX"

definition tok :: "thr_r \<Rightarrow> bool" where
  "tok x \<longleftrightarrow> (tpc x = Off \<longleftrightarrow> cpu x = None) \<and> (tpc x \<in> {ReadActive, Check, Cmpxchg, Lock, Reread} \<longrightarrow> \<not> updated x)
     \<and> (\<forall>m. tpc x = RollFlush m \<longrightarrow> m < 3)"

definition inv_r :: "state \<Rightarrow> bool" where
  "inv_r s \<longleftrightarrow> wf s \<and> (\<forall>v \<in> vms s. vok (gen s) v) \<and> (\<forall>x \<in> set (thr s). tok x) \<and> (\<forall>m \<in> set (tlb s). m < 2 ^ 16)"

lemma set_upd_dest: "x \<in> set (xs[i := y]) \<Longrightarrow> x = y \<or> x \<in> set xs"
  using set_update_subset_insert by fastforce

lemma inv_r_init: "inv_r init"
  by (simp add: inv_r_def init_def wf_def vms_def vok_def tok_def thr0_def ZERO_def INVALID_def NIDX_def NVM_def NCPU_def NT_def)

lemma vok_mono: "vok g v \<Longrightarrow> g \<le> h \<Longrightarrow> vok h v" by (simp add: vok_def)

lemma add_lt: "m < 2 ^ n \<Longrightarrow> i < n \<Longrightarrow> add m i < 2 ^ n"
proof -
  assume m: "m < 2 ^ n" and i: "i < n"
  show ?thesis
  proof (cases "has m i")
    case False
    define P :: nat where "P = 2 ^ Suc i"
    define Q :: nat where "Q = 2 ^ (n - Suc i)"
    have PQ: "P * Q = 2 ^ n" unfolding P_def Q_def power_add[symmetric] using i by simp
    have P2: "P = 2 ^ i + 2 ^ i" by (simp add: P_def)
    have r: "m mod P = 2 ^ i * (m div 2 ^ i mod 2) + m mod 2 ^ i"
      unfolding P_def by (metis mod_mult2_eq power_Suc2)
    have r0: "m div 2 ^ i mod 2 = 0" using False by (simp add: has_def odd_iff_mod_2_eq_one)
    have rl: "m mod P < 2 ^ i" using r r0 by simp
    have q: "m div P < Q" using m PQ by (metis div_less_iff_less_mult mult.commute P_def zero_less_numeral zero_less_power)
    have e: "m = P * (m div P) + m mod P" by simp
    have "m + 2 ^ i < P * (m div P) + P" using e rl P2 by linarith
    also have "\<dots> = P * (m div P + 1)" by simp
    also have "\<dots> \<le> P * Q" using q by (intro mult_le_mono2) simp
    finally show ?thesis using False PQ by (simp add: add_def)
  qed (simp add: add_def m)
qed


lemma alloc_some:
  assumes "alloc_from s vm from = Some (s', w)"
  shows "s' = s\<lparr>bitmap := add (bitmap s) (vi w), cur_idx := vi w, ids := (ids s)[vm := w]\<rparr>" "vg w = gen s" "vi w < NIDX"
  using assms by (auto simp: alloc_from_def Let_def dest!: find_Some_iff[THEN iffD1]
                       split: option.splits) (* *)

lemma tbit_lt: "i < NIDX \<Longrightarrow> v < NVM \<Longrightarrow> tbit i v < 16"
  by (simp add: tbit_def NIDX_def NVM_def)

lemma inv_r_run_guest:
  assumes iv: "inv_r s" and t: "t < 5" shows "inv_r (run_guest s t)"
proof -
  have w: "wf s" using iv by (simp add: inv_r_def)
  define c where "c = dflt 0 (cpu (thr s ! t))"
  have c: "c < 2" unfolding c_def by (rule dflt_cpu[OF w t])
  have l: "length (vttbr s) = 2" "length (tlb s) = 2" using w by (simp_all add: wf_def)
  have "vttbr s ! c \<in> vms s" using c l by (simp add: vms_def)
  then have i: "vi (vttbr s ! c) < NIDX" using iv by (simp add: inv_r_def vok_def)
  have b: "tbit (vi (vttbr s ! c)) (vm_of t) < 16" using i vm_of_lt[OF t] by (simp add: tbit_lt NVM_def)
  have m: "tlb s ! c < 2 ^ 16" using iv c l by (simp add: inv_r_def)
  have a: "add (tlb s ! c) (tbit (vi (vttbr s ! c)) (vm_of t)) < 2 ^ 16" by (rule add_lt[OF m b])
  have "\<forall>x \<in> set ((tlb s)[c := add (tlb s ! c) (tbit (vi (vttbr s ! c)) (vm_of t))]). x < 2 ^ 16"
    using iv a by (auto simp: inv_r_def dest!: set_upd_dest)
  then show ?thesis using iv unfolding run_guest_def Let_def c_def[symmetric]
    by (simp add: inv_r_def wf_def vms_def)
qed

lemma inv_r_enter:
  assumes iv: "inv_r s" and t: "t < 5" and k: "cpu (thr s ! t) \<noteq> None" shows "inv_r (enter s t c)"
proof -
  have l: "length (thr s) = 5" using iv by (simp add: inv_r_def wf_def)
  have tk: "tok (thr s ! t)" using iv t l by (simp add: inv_r_def)
  have "inv_r (set_pc s t Guest)"
    using iv t l k tk unfolding inv_r_def set_pc_def set_thr_def
    by (auto simp: wf_def vms_def tok_def dest!: set_upd_dest) (metis nth_mem)+
  then have "inv_r ((set_pc s t Guest)\<lparr>shared := b\<rparr>)" for b by (simp add: inv_r_def wf_def vms_def)
  then show ?thesis unfolding enter_def Let_def using t by (simp add: inv_r_run_guest)
qed

lemma inv_r_set_pc:
  assumes iv: "inv_r s" and t: "t < 5" and p: "tok ((thr s ! t)\<lparr>tpc := p\<rparr>)" shows "inv_r (set_pc s t p)"
proof -
  have l: "length (thr s) = 5" using iv by (simp add: inv_r_def wf_def)
  have c: "cpu ((thr s ! t)\<lparr>tpc := p\<rparr>) = cpu (thr s ! t)" by simp
  have "thr s ! t \<in> set (thr s)" using t l by simp
  then have "\<forall>c. cpu (thr s ! t) = Some c \<longrightarrow> c < 2" using iv by (simp add: inv_r_def wf_def)
  then show ?thesis using iv t l p unfolding inv_r_def set_pc_def set_thr_def
    by (auto simp: wf_def vms_def dest!: set_upd_dest)
qed

lemma inv_r_vttbr:
  assumes iv: "inv_r s" and "k < 2" "i < 4" shows "inv_r (s\<lparr>vttbr := (vttbr s)[k := ids s ! i]\<rparr>)"
proof -
  have "ids s ! i \<in> vms s" using iv assms by (simp add: inv_r_def wf_def vms_def)
  then show ?thesis using iv by (auto simp: inv_r_def wf_def vms_def dest!: set_upd_dest)
qed

lemma inv_r_set_thr:
  assumes iv: "inv_r s" and t: "t < 5" and x: "tok x" "cpu x = cpu (thr s ! t)" "vok (gen s) (tv x)" "vok (gen s) (told x)"
  shows "inv_r (set_thr s t x)"
proof -
  have l: "length (thr s) = 5" using iv by (simp add: inv_r_def wf_def)
  have "thr s ! t \<in> set (thr s)" using t l by simp
  then have "\<forall>c. cpu (thr s ! t) = Some c \<longrightarrow> c < 2" using iv by (simp add: inv_r_def wf_def)
  then show ?thesis using iv t l x unfolding inv_r_def set_thr_def
    by (auto simp: wf_def vms_def dest!: set_upd_dest)
qed

lemma inv_r_lists:
  assumes iv: "inv_r s" and k: "k < 2" and v: "vok (gen s) v"
  shows "inv_r (s\<lparr>active := (active s)[k := v]\<rparr>)" "inv_r (s\<lparr>reserved := (reserved s)[k := v]\<rparr>)"
    "i < 4 \<Longrightarrow> inv_r (s\<lparr>ids := (ids s)[i := v]\<rparr>)"
  using iv k v by (auto simp: inv_r_def wf_def vms_def dest!: set_upd_dest)

lemma inv_r_flags [simp]:
  "inv_r (s\<lparr>locked := b\<rparr>) = inv_r s" "inv_r (s\<lparr>bitmap := m\<rparr>) = inv_r s" "inv_r (s\<lparr>cur_idx := i\<rparr>) = inv_r s"
  by (simp_all add: inv_r_def wf_def vms_def)

lemma vok_s: "inv_r s \<Longrightarrow> v \<in> vms s \<Longrightarrow> vok (gen s) v" by (simp add: inv_r_def)

lemma alloc_inv:
  assumes iv: "inv_r s" and vm: "vm < 4" and a: "alloc_from s vm from = Some (s2, w)"
  shows "inv_r s2" "vok (gen s) w" "thr s2 = thr s" "gen s2 = gen s"
proof -
  obtain i where i: "find (\<lambda>i. \<not> has (bitmap s) i) [from..<NIDX] = Some i"
    and e: "s2 = s\<lparr>bitmap := add (bitmap s) i, cur_idx := i, ids := (ids s)[vm := \<lparr>vg = gen s, vi = i\<rparr>]\<rparr>"
    and wv: "w = \<lparr>vg = gen s, vi = i\<rparr>"
    using a by (auto simp: alloc_from_def Let_def)
  have "i < NIDX" using i by (auto simp: find_Some_iff)
  then show w: "vok (gen s) w" by (simp add: wv vok_def)
  have "s2 = (s\<lparr>ids := (ids s)[vm := w]\<rparr>)\<lparr>bitmap := add (bitmap s) i, cur_idx := i\<rparr>" by (simp add: e wv)
  moreover have "inv_r (s\<lparr>ids := (ids s)[vm := w]\<rparr>)" by (rule inv_r_lists(3)[OF iv _ w vm, of 0]) simp
  ultimately show "inv_r s2" by simp
  show "thr s2 = thr s" "gen s2 = gen s" by (simp_all add: e)
qed

lemma inv_r_resmap:
  assumes iv: "inv_r s" and v: "vok (gen s) nv"
  shows "inv_r (s\<lparr>reserved := map (\<lambda>x. if x = u then nv else x) (reserved s)\<rparr>)"
  using iv v by (auto simp: inv_r_def wf_def vms_def)

lemma inv_r_gen: "inv_r s \<Longrightarrow> gen s \<le> g \<Longrightarrow> inv_r (s\<lparr>gen := g\<rparr>)"
  by (auto simp: inv_r_def wf_def vms_def intro: vok_mono)

lemma inv_r_tlb0: "inv_r s \<Longrightarrow> inv_r (s\<lparr>tlb := replicate NCPU 0\<rparr>)"
  by (simp add: inv_r_def wf_def vms_def NCPU_def)

lemma inv_r_step:
  assumes iv: "inv_r s" and c: "c \<in> set cmds" and st: "rstep r s c = Some s'"
  shows "inv_r s'"
proof -
  have w: "wf s" and vk: "\<And>v. v \<in> vms s \<Longrightarrow> vok (gen s) v" and tk: "\<And>x. x \<in> set (thr s) \<Longrightarrow> tok x"
    and tl: "\<And>m. m \<in> set (tlb s) \<Longrightarrow> m < 2 ^ 16" using iv by (auto simp: inv_r_def)
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    "length (tlb s) = 2" "length (thr s) = 5" using w by (simp_all add: wf_def)
  have hy: "inv_r s" by (rule iv)
  have vv: "\<And>i. i < 4 \<Longrightarrow> vg (ids s ! i) \<le> gen s \<and> vi (ids s ! i) < NIDX"
    "\<And>i. i < 2 \<Longrightarrow> vg (active s ! i) \<le> gen s \<and> vi (active s ! i) < NIDX"
    "\<And>i. i < 2 \<Longrightarrow> vg (reserved s ! i) \<le> gen s \<and> vi (reserved s ! i) < NIDX"
    "\<And>i. i < 2 \<Longrightarrow> vg (vttbr s ! i) \<le> gen s \<and> vi (vttbr s ! i) < NIDX"
    "\<And>i. i < 5 \<Longrightarrow> vg (tv (thr s ! i)) \<le> gen s \<and> vi (tv (thr s ! i)) < NIDX"
    "\<And>i. i < 5 \<Longrightarrow> vg (told (thr s ! i)) \<le> gen s \<and> vi (told (thr s ! i)) < NIDX"
    using vk l by (auto simp: vok_def vms_def)
  have tk': "\<And>i. i < 5 \<Longrightarrow> tok (thr s ! i)" "\<And>i. i < 2 \<Longrightarrow> tlb s ! i < 2 ^ 16" using tk tl l by auto
  from c show ?thesis
  proof (cases rule: cmds_cases)
    case (1 t k) then show ?thesis using st hy vv tk' vm_of_lt
      by (auto simp: rstep_def inv_r_def wf_def set_thr_def Let_def tok_def vms_def vok_def nth_mem
               dest!: set_upd_dest split: if_splits)
  next
    case (2 t) then show ?thesis using st hy vv tk' vm_of_lt
      by (auto simp: rstep_def inv_r_def wf_def set_thr_def Let_def tok_def vms_def vok_def thr0_def ZERO_def INVALID_def nth_mem
               dest!: set_upd_dest split: if_splits)
  next
    case (4 t) then show ?thesis using st inv_r_run_guest[OF hy] by (auto simp: rstep_def split: if_splits)
  next
    case (5 t k)
    obtain m where m: "tpc (thr s ! t) = RollFlush m" "\<not> has m k"
      using st 5 by (auto simp: rstep_def split: pc.splits if_splits)
    define x where "x = (if active s ! k = ZERO \<and> keep_reserved r then reserved s ! k else active s ! k)"
    define d where "d = add m k"
    have e0: "s' = set_pc (s\<lparr>active := (active s)[k := ZERO], bitmap := add (bitmap s) (vi x), reserved := (reserved s)[k := x]\<rparr>) t
                     (if d = 2 ^ NCPU - 1 then RollTlbi else RollFlush d)"
      using st 5 m unfolding x_def d_def by (simp add: rstep_def Let_def)
    have e: "s' = set_pc (((s\<lparr>active := (active s)[k := ZERO]\<rparr>)\<lparr>reserved := (reserved s)[k := x]\<rparr>)\<lparr>bitmap := add (bitmap s) (vi x)\<rparr>) t
                     (if d = 2 ^ NCPU - 1 then RollTlbi else RollFlush d)"
    proof -
      have r: "s\<lparr>active := (active s)[k := ZERO], bitmap := add (bitmap s) (vi x), reserved := (reserved s)[k := x]\<rparr>
          = ((s\<lparr>active := (active s)[k := ZERO]\<rparr>)\<lparr>reserved := (reserved s)[k := x]\<rparr>)\<lparr>bitmap := add (bitmap s) (vi x)\<rparr>"
        by (cases s) simp
      show ?thesis unfolding e0 r ..
    qed
    have xo: "vok (gen s) x" using vv(2)[OF 5(2)] vv(3)[OF 5(2)] by (simp add: x_def vok_def)
    have z: "vok (gen s) ZERO" using hy by (simp add: inv_r_def vms_def)
    have i1: "inv_r ((s\<lparr>active := (active s)[k := ZERO]\<rparr>)\<lparr>reserved := (reserved s)[k := x]\<rparr>)"
      using inv_r_lists(2)[OF inv_r_lists(1)[OF hy 5(2) z] 5(2)] xo by simp
    have m3: "m < 3" using tk'(1)[OF 5(1)] m by (simp add: tok_def)
    have d4: "d < 4" using add_lt[of m 2 k] m3 5(2) by (simp add: d_def)
    have "tok ((thr s ! t)\<lparr>tpc := (if d = 2 ^ NCPU - 1 then RollTlbi else RollFlush d)\<rparr>)"
      using tk'(1)[OF 5(1)] m d4 by (auto simp: tok_def NCPU_def)
    then show ?thesis unfolding e by (intro inv_r_set_pc) (use i1 5 in simp_all)
  next
    case (3 t) show ?thesis
    proof (cases "cpu (thr s ! t)")
      case None then show ?thesis using 3 st by (simp add: rstep_def)
    next
      case (Some k)
      have k: "k < 2" using Some w 3 l by (auto simp: wf_def)
      show ?thesis
      proof (cases "tpc (thr s ! t)")
        case Off then show ?thesis using 3 Some st by (simp add: rstep_def next_step_def)
      next
        case Loaded
        have e: "s' = (if fixed r then enter s t k else set_pc s t ReadId)"
          using 3 Some st Loaded by (simp add: rstep_def next_step_def)
        have "tok ((thr s ! t)\<lparr>tpc := ReadId\<rparr>)" using tk'(1)[OF 3(1)] Some by (simp add: tok_def)
        then show ?thesis unfolding e using inv_r_enter[OF hy 3(1)] inv_r_set_pc[OF hy 3(1)] Some by simp
      next
        case ReadId
        have e: "s' = set_thr s t ((thr s ! t)\<lparr>tv := ids s ! vm_of t, updated := False, tpc := ReadActive\<rparr>)"
          using 3 Some st ReadId by (simp add: rstep_def next_step_def Let_def)
        show ?thesis unfolding e by (rule inv_r_set_thr[OF hy 3(1)])
          (use Some vv(1)[OF vm_of_lt[OF 3(1)]] vv(6)[OF 3(1)] in \<open>simp_all add: tok_def vok_def\<close>)
      next
        case ReadActive
        have e: "s' = set_thr s t ((thr s ! t)\<lparr>told := active s ! k, tpc := Check\<rparr>)"
          using 3 Some st ReadActive by (simp add: rstep_def next_step_def Let_def)
        show ?thesis unfolding e by (rule inv_r_set_thr[OF hy 3(1)])
          (use Some ReadActive tk'(1)[OF 3(1)] vv(5)[OF 3(1)] vv(2)[OF k] in \<open>simp_all add: tok_def vok_def\<close>)
      next
        case Check
        obtain p where e: "s' = set_pc s t p" "p \<in> {Cmpxchg, Lock}"
          using 3 Some st Check by (auto simp: rstep_def next_step_def Let_def)
        show ?thesis unfolding e(1) by (rule inv_r_set_pc[OF hy 3(1)])
          (use e(2) Some Check tk'(1)[OF 3(1)] in \<open>auto simp: tok_def\<close>)
      next
        case Cmpxchg
        define s1 where "s1 = (if active s ! k = told (thr s ! t) then s\<lparr>active := (active s)[k := tv (thr s ! t)]\<rparr> else s)"
        obtain p where e: "s' = set_pc s1 t p" "p \<in> {LoadVttbr, Lock}"
          using 3 Some st Cmpxchg by (auto simp: rstep_def next_step_def Let_def s1_def)
        have i1: "inv_r s1" using inv_r_lists(1)[OF hy k, of "tv (thr s ! t)"] vv(5)[OF 3(1)] hy
          by (simp add: s1_def vok_def)
        have th: "thr s1 = thr s" by (simp add: s1_def)
        show ?thesis unfolding e(1) by (rule inv_r_set_pc[OF i1 3(1)])
          (use e(2) Some Cmpxchg tk'(1)[OF 3(1)] th in \<open>auto simp: tok_def\<close>)
      next
        case Lock
        have e: "s' = set_pc (s\<lparr>locked := True\<rparr>) t Reread"
          using 3 Some st Lock by (simp add: rstep_def next_step_def split: if_splits)
        show ?thesis unfolding e by (rule inv_r_set_pc) (use hy 3 Some Lock tk'(1)[OF 3(1)] in \<open>auto simp: tok_def\<close>)
      next
        case Reread
        obtain p where e: "s' = set_thr s t ((thr s ! t)\<lparr>tv := ids s ! vm_of t, tpc := p\<rparr>)" "p \<in> {SetActive, NewVmid}"
          using 3 Some st Reread by (auto simp: rstep_def next_step_def Let_def)
        show ?thesis unfolding e(1) by (rule inv_r_set_thr[OF hy 3(1)])
          (use e(2) Some vv(1)[OF vm_of_lt[OF 3(1)]] vv(6)[OF 3(1)] in \<open>auto simp: tok_def vok_def\<close>)
      next
        case NewVmid
        let ?vm = "vm_of t"
        have vm: "?vm < 4" by (rule vm_of_lt[OF 3(1)])
        define s0 where "s0 = set_thr s t ((thr s ! t)\<lparr>updated := True\<rparr>)"
        define v where "v = ids s0 ! ?vm"
        define nv where "nv = \<lparr>vg = gen s0, vi = vi v\<rparr>"
        define s1 where "s1 = s0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr>"
        have i0: "inv_r s0" unfolding s0_def by (rule inv_r_set_thr[OF hy 3(1)])
          (use Some NewVmid vv(5)[OF 3(1)] vv(6)[OF 3(1)] in \<open>simp_all add: tok_def vok_def\<close>)
        have g0: "gen s0 = gen s" "ids s0 = ids s" "length (thr s0) = 5" using l by (simp_all add: s0_def set_thr_def)
        have nvo: "vok (gen s) nv" using vv(1)[OF vm] g0 by (simp add: nv_def v_def vok_def)
        have i1: "inv_r s1" unfolding s1_def by (rule inv_r_resmap[OF i0]) (use nvo g0 in simp)
        have g1: "gen s1 = gen s" "thr s1 = thr s0" "length (thr s1) = 5" using g0 by (simp_all add: s1_def)
        have t1: "tok (thr s1 ! t)" "cpu (thr s1 ! t) = Some k"
          using g1 l Some 3(1) NewVmid by (simp_all add: s0_def set_thr_def tok_def)
        define s2 where "s2 = (if v \<noteq> ZERO then s1 else s0)"
        have i2: "inv_r s2" "gen s2 = gen s" "thr s2 = thr s0" using i0 i1 g0 g1 by (simp_all add: s2_def)
        have ns: "next_step r s t k = (if v \<noteq> ZERO \<and> ((\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v) \<or> \<not> has (bitmap s0) (vi v)) then
              Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>) t
                            ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
            else (case alloc_from s2 ?vm (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
          unfolding next_step_def Let_def NewVmid pc.case s0_def[symmetric] v_def[symmetric] nv_def[symmetric]
            s1_def[symmetric] s2_def[symmetric] by (rule refl)
        have rs: "rstep r s c = next_step r s t k" using 3 Some NewVmid by (simp add: rstep_def)
        have e: "s' = (if v \<noteq> ZERO \<and> ((\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v) \<or> \<not> has (bitmap s0) (vi v)) then
              set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>) t
                            ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>)
            else (case alloc_from s2 ?vm (cur_idx s2) of
                Some (s3, w) \<Rightarrow> set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)
              | None \<Rightarrow> set_pc s2 t RollGen))"
          using st unfolding rs ns by (auto split: if_splits option.splits)
        have to: "tok ((thr s1 ! t)\<lparr>tv := x, tpc := SetActive\<rparr>)" for x using t1 by (simp add: tok_def)
        have ok1: "inv_r (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>)"
        proof -
          have r: "s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[?vm := nv]\<rparr>
                 = (s1\<lparr>ids := (ids s1)[?vm := nv]\<rparr>)\<lparr>bitmap := add (bitmap s1) (vi v)\<rparr>" by (cases s1) simp
          show ?thesis unfolding r using inv_r_lists(3)[OF i1 _ _ vm, of 0 nv] nvo g1 by simp
        qed
        have ovs: "vok (gen s) (told (thr s1 ! t))" using vv(6)[OF 3(1)] g1 l 3(1) by (simp add: s0_def set_thr_def vok_def)
        show ?thesis
        proof (cases "v \<noteq> ZERO \<and> ((\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v) \<or> \<not> has (bitmap s0) (vi v))")
          case True then show ?thesis unfolding e
            by (simp, intro inv_r_set_thr[OF ok1 3(1)]) (use to nvo ovs g1 t1 in \<open>simp_all\<close>)
        next
          case False
          show ?thesis
          proof (cases "alloc_from s2 ?vm (cur_idx s2)")
            case None
            have "tok ((thr s2 ! t)\<lparr>tpc := RollGen\<rparr>)" using t1 i2 g1 by (simp add: tok_def)
            moreover have "s' = set_pc s2 t RollGen" using e unfolding if_not_P[OF False] None by simp
            ultimately show ?thesis by (simp add: inv_r_set_pc[OF i2(1) 3(1)])
          next
            case (Some a)
            then obtain s3 w where a: "alloc_from s2 ?vm (cur_idx s2) = Some (s3, w)" by (cases a) auto
            note ai = alloc_inv[OF i2(1) vm a]
            have "inv_r (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))"
              by (rule inv_r_set_thr[OF ai(1) 3(1)]) (use ai i2 g1 to ovs t1 in \<open>simp_all\<close>)
            moreover have "s' = set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)" using e unfolding if_not_P[OF False] a by simp
            ultimately show ?thesis by simp
          qed
        qed
      next
        case RollGen
        have e: "s' = set_pc ((s\<lparr>gen := gen s + 1\<rparr>)\<lparr>bitmap := 0\<rparr>) t (RollFlush 0)"
          using 3 Some st RollGen by (simp add: rstep_def)
        show ?thesis unfolding e by (rule inv_r_set_pc) (use inv_r_gen[OF hy, of "gen s + 1"] 3 Some in \<open>auto simp: tok_def\<close>)
      next
        case (RollFlush m) then show ?thesis using 3 Some st by (simp add: rstep_def next_step_def)
      next
        case RollTlbi
        define s1 where "s1 = (if tlbi_on_rollover r then s\<lparr>tlb := replicate NCPU 0\<rparr> else s)"
        obtain s2 w where a: "alloc_from s1 (vm_of t) 1 = Some (s2, w)"
          and e: "s' = set_thr s2 t ((thr s2 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)"
          using 3 Some st RollTlbi by (auto simp: rstep_def next_step_def Let_def s1_def split: option.splits)
        have i1: "inv_r s1" "thr s1 = thr s" "gen s1 = gen s" using inv_r_tlb0[OF hy] hy by (simp_all add: s1_def)
        note ai = alloc_inv[OF i1(1) vm_of_lt[OF 3(1)] a]
        show ?thesis unfolding e by (rule inv_r_set_thr[OF ai(1) 3(1)])
          (use ai i1 Some vv(6)[OF 3(1)] in \<open>auto simp: tok_def vok_def\<close>)
      next
        case SetActive
        have e: "s' = set_pc ((s\<lparr>active := (active s)[k := tv (thr s ! t)]\<rparr>)\<lparr>locked := False\<rparr>) t LoadVttbr"
          using 3 Some st SetActive by (simp add: rstep_def next_step_def)
        have "inv_r (s\<lparr>active := (active s)[k := tv (thr s ! t)]\<rparr>)"
          using inv_r_lists(1)[OF hy k] vv(5)[OF 3(1)] by (simp add: vok_def)
        then show ?thesis unfolding e by (intro inv_r_set_pc) (use 3 Some in \<open>auto simp: tok_def\<close>)
      next
        case LoadVttbr
        define s1 where "s1 = (if fixed r \<or> updated (thr s ! t) then s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr> else s)"
        have e: "s' = (if fixed r then set_pc s1 t Loaded else enter s1 t k)"
          using 3 Some st LoadVttbr by (cases "fixed r"; cases "updated (thr s ! t)") (simp_all add: rstep_def next_step_def s1_def Let_def)
        have i1: "inv_r s1" unfolding s1_def using inv_r_vttbr[OF hy k vm_of_lt[OF 3(1)]] hy by simp
        have th: "thr s1 = thr s" by (simp add: s1_def)
        have "tok ((thr s1 ! t)\<lparr>tpc := Loaded\<rparr>)" using tk'(1)[OF 3(1)] Some th by (simp add: tok_def)
        then show ?thesis unfolding e using inv_r_enter[OF i1 3(1)] inv_r_set_pc[OF i1 3(1)] Some th by simp
      next
        case Guest
        have e: "s' = set_pc s t Loaded" using 3 Some st Guest by (simp add: rstep_def next_step_def)
        show ?thesis unfolding e by (rule inv_r_set_pc[OF hy 3(1)]) (use Some in \<open>auto simp: tok_def\<close>)
      qed
    qed
  qed
qed


section \<open>Values that are not read\<close>

text \<open>A CPU's vttbr is read only while a thread runs on it; with the fix, only once the thread
  has loaded it (Loaded, Guest). A thread's tv, told and updated are read only at some steps.\<close>
definition live :: "rules \<Rightarrow> thr_r list \<Rightarrow> nat \<Rightarrow> bool" where
  "live r ts c \<longleftrightarrow> (\<exists>x \<in> set ts. cpu x = Some c \<and> (fixed r \<longrightarrow> tpc x \<in> {Loaded, Guest}))"

definition TV :: "pc set" where "TV = {ReadActive, Check, Cmpxchg, SetActive}"
definition TO :: "pc set" where "TO = {Check, Cmpxchg}"
definition UP :: "pc \<Rightarrow> bool" where
  "UP p \<longleftrightarrow> (case p of RollFlush _ \<Rightarrow> True | q \<Rightarrow> q \<in> {NewVmid, RollGen, RollTlbi, SetActive, LoadVttbr})"

definition tsim :: "thr_r \<Rightarrow> thr_r \<Rightarrow> bool" where
  "tsim x y \<longleftrightarrow> cpu x = cpu y \<and> tpc x = tpc y \<and> (tpc x \<in> TV \<longrightarrow> tv x = tv y) \<and> (tpc x \<in> TO \<longrightarrow> told x = told y)
     \<and> (UP (tpc x) \<longrightarrow> updated x = updated y)"

definition sim :: "rules \<Rightarrow> state \<Rightarrow> state \<Rightarrow> bool" where
  "sim r s s' \<longleftrightarrow> gen s = gen s' \<and> ids s = ids s' \<and> active s = active s' \<and> reserved s = reserved s'
     \<and> bitmap s = bitmap s' \<and> cur_idx s = cur_idx s' \<and> locked s = locked s' \<and> tlb s = tlb s'
     \<and> zero_flag s = zero_flag s' \<and> stale s = stale s' \<and> shared s = shared s'
     \<and> length (thr s) = length (thr s') \<and> (\<forall>t < length (thr s). tsim (thr s ! t) (thr s' ! t))
     \<and> length (vttbr s) = length (vttbr s') \<and> (\<forall>c < length (vttbr s). live r (thr s) c \<longrightarrow> vttbr s ! c = vttbr s' ! c)"

lemma tsim_refl [simp]: "tsim x x" by (simp add: tsim_def)

lemma sim_refl [simp]: "sim r s s" by (simp add: sim_def)

lemma sim_flags [simp]:
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>locked := b\<rparr>) (s'\<lparr>locked := b\<rparr>)" "sim r s s' \<Longrightarrow> sim r (s\<lparr>bitmap := m\<rparr>) (s'\<lparr>bitmap := m\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>cur_idx := i\<rparr>) (s'\<lparr>cur_idx := i\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>gen := g\<rparr>) (s'\<lparr>gen := g\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>ids := xs\<rparr>) (s'\<lparr>ids := xs\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>active := xs\<rparr>) (s'\<lparr>active := xs\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>reserved := xs\<rparr>) (s'\<lparr>reserved := xs\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>tlb := ns\<rparr>) (s'\<lparr>tlb := ns\<rparr>)"
  "sim r s s' \<Longrightarrow> sim r (s\<lparr>shared := b\<rparr>) (s'\<lparr>shared := b\<rparr>)"
  by (simp_all add: sim_def)

text \<open>Changing one thread keeps the agreement if it makes no CPU's vttbr readable that was not.\<close>
lemma sim_set_thr:
  assumes s: "sim r s s'" and t: "t < length (thr s)" and x: "tsim x x'"
    and lg: "\<And>k. cpu x = Some k \<Longrightarrow> (fixed r \<longrightarrow> tpc x \<in> {Loaded, Guest}) \<Longrightarrow>
                 cpu (thr s ! t) = Some k \<and> (fixed r \<longrightarrow> tpc (thr s ! t) \<in> {Loaded, Guest})"
  shows "sim r (set_thr s t x) (set_thr s' t x')"
proof -
  have "live r (thr s) k" if "live r ((thr s)[t := x]) k" for k
  proof -
    from that obtain y where y: "y \<in> set ((thr s)[t := x])" "cpu y = Some k" "fixed r \<longrightarrow> tpc y \<in> {Loaded, Guest}"
      by (auto simp: live_def)
    show ?thesis
    proof (cases "y = x")
      case True
      then have "cpu (thr s ! t) = Some k \<and> (fixed r \<longrightarrow> tpc (thr s ! t) \<in> {Loaded, Guest})" using lg y by blast
      then show ?thesis unfolding live_def using t by (metis nth_mem)
    next
      case False then have "y \<in> set (thr s)" using y(1) set_upd_dest by fastforce
      then show ?thesis unfolding live_def using y by blast
    qed
  qed
  then show ?thesis using s t x unfolding sim_def set_thr_def by (auto simp: nth_list_update)
qed

text \<open>... or if it writes the vttbr of its CPU at the same time.\<close>
lemma sim_set_thr_vttbr:
  assumes s: "sim r s s'" and t: "t < length (thr s)" and x: "tsim x x'" and k: "k < length (vttbr s)"
    and c: "cpu x = Some k" "\<forall>j. cpu (thr s ! t) = Some j \<longrightarrow> j = k"
  shows "sim r (set_thr (s\<lparr>vttbr := (vttbr s)[k := v]\<rparr>) t x) (set_thr (s'\<lparr>vttbr := (vttbr s')[k := v]\<rparr>) t x')"
proof -
  have lv: "live r (thr s) j" if "live r ((thr s)[t := x]) j" "j \<noteq> k" for j
  proof -
    from that(1) obtain y where y: "y \<in> set ((thr s)[t := x])" "cpu y = Some j" "fixed r \<longrightarrow> tpc y \<in> {Loaded, Guest}"
      by (auto simp: live_def)
    have "y \<noteq> x" using y(2) c(1) that(2) by auto
    then have "y \<in> set (thr s)" using y(1) set_upd_dest by fastforce
    then show ?thesis unfolding live_def using y by blast
  qed
  have e: "gen s = gen s'" "ids s = ids s'" "active s = active s'" "reserved s = reserved s'" "bitmap s = bitmap s'"
    "cur_idx s = cur_idx s'" "locked s = locked s'" "tlb s = tlb s'" "zero_flag s = zero_flag s'" "stale s = stale s'"
    "shared s = shared s'" "length (thr s) = length (thr s')" "length (vttbr s) = length (vttbr s')"
    using s by (simp_all add: sim_def)
  have th: "\<forall>u < length (thr s). tsim ((thr s)[t := x] ! u) ((thr s')[t := x'] ! u)"
    using s x t e(12) by (auto simp: sim_def nth_list_update)
  have vt: "\<forall>j < length (vttbr s). live r ((thr s)[t := x]) j \<longrightarrow> (vttbr s)[k := v] ! j = (vttbr s')[k := v] ! j"
  proof (intro allI impI)
    fix j assume j: "j < length (vttbr s)" and l: "live r ((thr s)[t := x]) j"
    show "(vttbr s)[k := v] ! j = (vttbr s')[k := v] ! j"
    proof (cases "j = k")
      case False then show ?thesis using lv[OF l False] s j e(13) by (simp add: sim_def)
    qed (use k e(13) in simp)
  qed
  show ?thesis unfolding sim_def set_thr_def using e th vt by simp
qed

lemma sim_set_pc:
  assumes "sim r s s'" "t < length (thr s)"
    and "fixed r \<longrightarrow> p \<in> {Loaded, Guest} \<longrightarrow> tpc (thr s ! t) \<in> {Loaded, Guest}"
    and "p \<in> TV \<longrightarrow> tv (thr s ! t) = tv (thr s' ! t)" "p \<in> TO \<longrightarrow> told (thr s ! t) = told (thr s' ! t)"
    and "UP p \<longrightarrow> updated (thr s ! t) = updated (thr s' ! t)"
  shows "sim r (set_pc s t p) (set_pc s' t p)"
  unfolding set_pc_def
proof (rule sim_set_thr)
  have "tsim (thr s ! t) (thr s' ! t)" using assms(1,2) by (simp add: sim_def)
  then show "tsim ((thr s ! t)\<lparr>tpc := p\<rparr>) ((thr s' ! t)\<lparr>tpc := p\<rparr>)" using assms(4-6) by (simp add: tsim_def)
qed (use assms in auto)

lemma sim_vttbr:
  assumes s: "sim r s s'" and k: "k < length (vttbr s)"
  shows "sim r (s\<lparr>vttbr := (vttbr s)[k := v]\<rparr>) (s'\<lparr>vttbr := (vttbr s')[k := v]\<rparr>)"
proof -
  have l: "length (vttbr s') = length (vttbr s)" using s by (simp add: sim_def)
  have "\<forall>j < length (vttbr s). live r (thr s) j \<longrightarrow> (vttbr s)[k := v] ! j = (vttbr s')[k := v] ! j"
    using s k l by (auto simp: sim_def nth_list_update)
  then show ?thesis using s by (simp add: sim_def)
qed

lemma sim_eqs:
  assumes "sim r s s'"
  shows "gen s' = gen s" "ids s' = ids s" "active s' = active s" "reserved s' = reserved s" "bitmap s' = bitmap s"
    "cur_idx s' = cur_idx s" "locked s' = locked s" "tlb s' = tlb s" "length (thr s') = length (thr s)"
    "length (vttbr s') = length (vttbr s)" "map cpu (thr s') = map cpu (thr s)" "map tpc (thr s') = map tpc (thr s)"
    "zero_flag s' = zero_flag s" "stale s' = stale s" "shared s' = shared s"
    "\<And>t. t < length (thr s) \<Longrightarrow> tsim (thr s ! t) (thr s' ! t)"
  using assms by (auto simp: sim_def tsim_def intro: nth_equalityI)

lemma sim_live: "sim r s s' \<Longrightarrow> live r (thr s') = live r (thr s)"
proof -
  assume a: "sim r s s'"
  have m: "map (\<lambda>x. (cpu x, tpc x)) (thr s') = map (\<lambda>x. (cpu x, tpc x)) (thr s)"
    using a by (auto simp: sim_def tsim_def intro: nth_equalityI)
  have g: "live r ts c = (\<exists>y \<in> set (map (\<lambda>x. (cpu x, tpc x)) ts). fst y = Some c \<and> (fixed r \<longrightarrow> snd y \<in> {Loaded, Guest}))"
    for ts c by (auto simp: live_def)
  show ?thesis by (simp add: fun_eq_iff g m del: list.map_comp)
qed

lemma sim_run_guest:
  assumes s: "sim r s s'" and t: "t < length (thr s)" and g: "tpc (thr s ! t) = Guest" and k: "cpu (thr s ! t) = Some k"
    and kl: "k < length (vttbr s)"
  shows "sim r (run_guest s t) (run_guest s' t)"
proof -
  have "live r (thr s) k" using t g k unfolding live_def by (metis insertCI nth_mem)
  then have v: "vttbr s' ! k = vttbr s ! k" using s kl by (simp add: sim_def)
  have c: "cpu (thr s' ! t) = Some k" using sim_eqs(16)[OF s t] k by (simp add: tsim_def)
  show ?thesis using s v c k unfolding run_guest_def Let_def by (simp add: sim_def dflt_def)
qed

lemma sim_enter:
  assumes s: "sim r s s'" and w: "wf s" and t: "t < 5" and k: "cpu (thr s ! t) = Some k"
    and on: "\<forall>u < 5. tpc (thr s ! u) \<noteq> Off \<longrightarrow> cpu (thr s ! u) \<noteq> None"
    and lg: "fixed r \<longrightarrow> tpc (thr s ! t) \<in> {Loaded, Guest}"
  shows "sim r (enter s t k) (enter s' t k)"
proof -
  have l: "length (thr s) = 5" "length (vttbr s) = 2" using w by (simp_all add: wf_def)
  have kl: "k < 2" using w k t l by (auto simp: wf_def)
  define s1 where "s1 = set_pc s t Guest"
  define s1' where "s1' = set_pc s' t Guest"
  have s1: "sim r s1 s1'" unfolding s1_def s1'_def by (rule sim_set_pc) (use s t l lg in \<open>auto simp: TV_def TO_def UP_def\<close>)
  have l1: "length (thr s1) = 5" "length (vttbr s1) = 2" "thr s1 ! t = (thr s ! t)\<lparr>tpc := Guest\<rparr>"
    "\<And>u. u \<noteq> t \<Longrightarrow> thr s1 ! u = thr s ! u" "vttbr s1 = vttbr s" using l t by (simp_all add: s1_def set_pc_def set_thr_def)
  have lv: "live r (thr s1) j \<Longrightarrow> vttbr s1' ! j = vttbr s1 ! j" if "j < 2" for j using s1 l1 that by (simp add: sim_def)
  have cu: "cpu (thr s1' ! u) = cpu (thr s1 ! u)" "tpc (thr s1' ! u) = tpc (thr s1 ! u)" if "u < 5" for u
    using sim_eqs(16)[OF s1, of u] that l1 by (simp_all add: tsim_def)
  have liv: "live r (thr s1) j" if "u < 5" "tpc (thr s1 ! u) = Guest" "cpu (thr s1 ! u) = Some j" for u j
    using that l1 unfolding live_def by (metis insertCI nth_mem)
  have cpu_lt: "cpu (thr s1 ! u) = Some j \<Longrightarrow> u < 5 \<Longrightarrow> j < 2" for u j
  proof -
    assume j: "cpu (thr s1 ! u) = Some j" and u: "u < 5"
    have "cpu (thr s1 ! u) = cpu (thr s ! u)" using l1 by (cases "u = t") simp_all
    moreover have "thr s ! u \<in> set (thr s)" using u l by simp
    ultimately show "j < 2" using w j by (auto simp: wf_def)
  qed
  have g: "u < 5 \<Longrightarrow> tpc (thr s1 ! u) = Guest \<Longrightarrow> \<exists>j. cpu (thr s1 ! u) = Some j" for u
    using on k l1 by (cases "u = t") auto
  have vk: "vttbr s1' ! k = vttbr s1 ! k" using lv[OF kl] liv[of t k] t l1 k by simp
  have P: "(u \<noteq> t \<and> tpc (thr s1' ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1' ! dflt 0 (cpu (thr s1' ! u))) = vi (vttbr s1' ! k))
         = (u \<noteq> t \<and> tpc (thr s1 ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1 ! dflt 0 (cpu (thr s1 ! u))) = vi (vttbr s1 ! k))" if u5: "u < 5" for u
  proof (cases "tpc (thr s1 ! u) = Guest")
    case True
    then obtain j where j: "cpu (thr s1 ! u) = Some j" using g u5 by blast
    then show ?thesis using cu[OF u5] vk lv[OF cpu_lt[OF j u5]] liv[OF u5 True j] by (simp add: dflt_def)
  qed (use cu[OF u5] in simp)
  have sh: "(\<exists>u \<in> set [0..<NT]. u \<noteq> t \<and> tpc (thr s1' ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1' ! dflt 0 (cpu (thr s1' ! u))) = vi (vttbr s1' ! k))
         = (\<exists>u \<in> set [0..<NT]. u \<noteq> t \<and> tpc (thr s1 ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1 ! dflt 0 (cpu (thr s1 ! u))) = vi (vttbr s1 ! k))"
    using P by (auto simp: NT_def)
  have sh': "shared s1' = shared s1" using s1 by (simp add: sim_def)
  define b where "b = (shared s1 \<or> (\<exists>u \<in> set [0..<NT]. u \<noteq> t \<and> tpc (thr s1 ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1 ! dflt 0 (cpu (thr s1 ! u))) = vi (vttbr s1 ! k)))"
  have e: "enter s t k = run_guest (s1\<lparr>shared := b\<rparr>) t" "enter s' t k = run_guest (s1'\<lparr>shared := b\<rparr>) t"
    unfolding enter_def Let_def s1_def[symmetric] s1'_def[symmetric] b_def using sh sh' by simp_all
  have "sim r (s1\<lparr>shared := b\<rparr>) (s1'\<lparr>shared := b\<rparr>)" using s1 by simp
  then show ?thesis unfolding e by (rule sim_run_guest) (use l1 t k kl in simp_all)
qed

lemma sim_alloc:
  assumes s: "sim r s s'" and a: "alloc_from s vm i = Some (s2, w)"
  shows "\<exists>s2'. alloc_from s' vm i = Some (s2', w) \<and> sim r s2 s2'"
proof -
  have e: "bitmap s' = bitmap s" "gen s' = gen s" "ids s' = ids s" using s by (simp_all add: sim_def)
  obtain n where n: "find (\<lambda>i. \<not> has (bitmap s) i) [i..<NIDX] = Some n"
    and s2: "s2 = s\<lparr>bitmap := add (bitmap s) n, cur_idx := n, ids := (ids s)[vm := \<lparr>vg = gen s, vi = n\<rparr>]\<rparr>"
    and w: "w = \<lparr>vg = gen s, vi = n\<rparr>"
    using a by (auto simp: alloc_from_def Let_def)
  have "alloc_from s' vm i = Some (s'\<lparr>bitmap := add (bitmap s) n, cur_idx := n, ids := (ids s)[vm := w]\<rparr>, w)"
    using n e w by (simp add: alloc_from_def Let_def)
  moreover have "sim r s2 (s'\<lparr>bitmap := add (bitmap s) n, cur_idx := n, ids := (ids s)[vm := w]\<rparr>)"
    using s unfolding s2 w by (simp add: sim_def)
  ultimately show ?thesis by blast
qed

lemma sim_alloc_none: "sim r s s' \<Longrightarrow> alloc_from s' vm i = None \<longleftrightarrow> alloc_from s vm i = None"
  by (simp add: alloc_from_def sim_def)


lemma ex_cpu: "(\<exists>y \<in> set ts. cpu y = Some k) \<longleftrightarrow> Some k \<in> set (map cpu ts)" by (auto simp: image_iff) (metis)

lemma set_thr_simps [simp]: "gen (set_thr s t x) = gen s" "ids (set_thr s t x) = ids s"
  "reserved (set_thr s t x) = reserved s" "bitmap (set_thr s t x) = bitmap s" "cur_idx (set_thr s t x) = cur_idx s"
  by (simp_all add: set_thr_def)

lemma sim_step:
  assumes hs: "inv_r s" and ix: "inv_r x" and sx: "sim r s x" and c: "c \<in> set cmds" and st: "rstep r s c = Some u"
  shows "\<exists>u'. rstep r x c = Some u' \<and> sim r u u'"
proof -
  have w: "wf s" using hs by (simp add: inv_r_def)
  have l: "length (ids s) = 4" "length (active s) = 2" "length (reserved s) = 2" "length (vttbr s) = 2"
    "length (tlb s) = 2" "length (thr s) = 5" using w by (simp_all add: wf_def)
  note E = sim_eqs[OF sx]
  have TT: "\<And>t. t < 5 \<Longrightarrow> tsim (thr s ! t) (thr x ! t)" using E(16) l by simp
  have CT: "\<And>t. t < 5 \<Longrightarrow> cpu (thr x ! t) = cpu (thr s ! t) \<and> tpc (thr x ! t) = tpc (thr s ! t)"
    using TT by (simp add: tsim_def)
  have tks: "\<And>t. t < 5 \<Longrightarrow> tok (thr s ! t)" using hs l by (simp add: inv_r_def)
  have tkx: "\<And>t. t < 5 \<Longrightarrow> tok (thr x ! t)" using ix E(9) l by (simp add: inv_r_def)
  have on: "\<forall>u < 5. tpc (thr s ! u) \<noteq> Off \<longrightarrow> cpu (thr s ! u) \<noteq> None" using tks by (simp add: tok_def)
  have cl: "\<And>t k. t < 5 \<Longrightarrow> cpu (thr s ! t) = Some k \<Longrightarrow> k < 2" using w l by (auto simp: wf_def)
  from c show ?thesis
  proof (cases rule: cmds_cases)
    case (1 t k)
    have off: "tpc (thr s ! t) = Off" "\<not> (\<exists>y \<in> set (thr s). cpu y = Some k)" using st 1 by (auto simp: rstep_def split: if_splits)
    have offx: "tpc (thr x ! t) = Off" "\<not> (\<exists>y \<in> set (thr x). cpu y = Some k)" using off CT[OF 1(1)] E(11)
      unfolding ex_cpu by simp_all
    have cn: "cpu (thr s ! t) = None" using tks[OF 1(1)] off by (simp add: tok_def)
    show ?thesis
    proof (cases "fixed r")
      case True
      have e: "u = set_thr s t ((thr s ! t)\<lparr>cpu := Some k, tpc := ReadId\<rparr>)" using st 1 off True by (simp add: rstep_def)
      have e': "rstep r x c = Some (set_thr x t ((thr x ! t)\<lparr>cpu := Some k, tpc := ReadId\<rparr>))" using 1 offx True by (simp add: rstep_def)
      have "sim r u (set_thr x t ((thr x ! t)\<lparr>cpu := Some k, tpc := ReadId\<rparr>))" unfolding e
        by (rule sim_set_thr[OF sx]) (use l 1 True in \<open>auto simp: tsim_def TV_def TO_def UP_def\<close>)
      then show ?thesis using e' by blast
    next
      case False
      have e: "u = set_thr (s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr>) t ((thr s ! t)\<lparr>cpu := Some k, tpc := Loaded\<rparr>)"
        using st 1 off False by (simp add: rstep_def)
      have e': "rstep r x c = Some (set_thr (x\<lparr>vttbr := (vttbr x)[k := ids x ! vm_of t]\<rparr>) t ((thr x ! t)\<lparr>cpu := Some k, tpc := Loaded\<rparr>))"
        using 1 offx False by (simp add: rstep_def)
      have "sim r u (set_thr (x\<lparr>vttbr := (vttbr x)[k := ids x ! vm_of t]\<rparr>) t ((thr x ! t)\<lparr>cpu := Some k, tpc := Loaded\<rparr>))"
        unfolding e E(2) by (rule sim_set_thr_vttbr[OF sx]) (use l 1 cn in \<open>auto simp: tsim_def TV_def TO_def UP_def\<close>)
      then show ?thesis using e' by blast
    qed
  next
    case (2 t)
    have ld: "tpc (thr s ! t) = Loaded" using st 2 by (auto simp: rstep_def split: if_splits)
    define c0 where "c0 = dflt 0 (cpu (thr s ! t))"
    have e: "u = set_thr (s\<lparr>active := (active s)[c0 := INVALID]\<rparr>) t thr0" using st 2 ld by (simp add: rstep_def c0_def)
    have e': "rstep r x c = Some (set_thr (x\<lparr>active := (active x)[c0 := INVALID]\<rparr>) t thr0)"
      using 2 ld CT[OF 2(1)] by (simp add: rstep_def c0_def)
    have "sim r u (set_thr (x\<lparr>active := (active x)[c0 := INVALID]\<rparr>) t thr0)" unfolding e E(3)
      by (rule sim_set_thr) (use sx l 2 in \<open>auto simp: thr0_def\<close>)
    then show ?thesis using e' by blast
  next
    case (4 t)
    have g: "tpc (thr s ! t) = Guest" and e: "u = run_guest s t" using st 4 by (auto simp: rstep_def split: if_splits)
    obtain k where k: "cpu (thr s ! t) = Some k" using on 4 g by auto
    have e': "rstep r x c = Some (run_guest x t)" using 4 g CT[OF 4(1)] by (simp add: rstep_def)
    have "sim r u (run_guest x t)" unfolding e by (rule sim_run_guest[OF sx]) (use l 4 g k cl in auto)
    then show ?thesis using e' by blast
  next
    case (5 t k)
    obtain m where m: "tpc (thr s ! t) = RollFlush m" "\<not> has m k"
      using st 5 by (auto simp: rstep_def split: pc.splits if_splits)
    define xx where "xx = (if active s ! k = ZERO \<and> keep_reserved r then reserved s ! k else active s ! k)"
    define p where "p = (if add m k = 2 ^ NCPU - 1 then RollTlbi else RollFlush (add m k))"
    define F where "F = (\<lambda>y. set_pc (y\<lparr>active := (active s)[k := ZERO], bitmap := add (bitmap s) (vi xx), reserved := (reserved s)[k := xx]\<rparr>) t p)"
    have e: "u = F s" using st 5 m unfolding F_def xx_def p_def by (simp add: rstep_def Let_def)
    have e': "rstep r x c = Some (F x)" using 5 m CT[OF 5(1)] E unfolding F_def xx_def p_def by (simp add: rstep_def Let_def)
    have "sim r (F s) (F x)" unfolding F_def
      by (rule sim_set_pc) (use sx l 5 m TT[OF 5(1)] in \<open>auto simp: p_def tsim_def TV_def TO_def UP_def sim_def\<close>)
    then show ?thesis using e e' by blast
  next
    case (3 t)
    obtain k where Some: "cpu (thr s ! t) = Some k" using st 3 by (cases "cpu (thr s ! t)") (auto simp: rstep_def)
    have k: "k < 2" using cl[OF 3(1) Some] .
    have rs: "rstep r s c = (if tpc (thr s ! t) = RollGen then Some (set_pc (s\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0)) else next_step r s t k)"
      using 3 Some by (simp add: rstep_def)
    have rx: "rstep r x c = (if tpc (thr s ! t) = RollGen then Some (set_pc (x\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0)) else next_step r x t k)"
      using 3 Some CT[OF 3(1)] E by (simp add: rstep_def)
    have tv: "tpc (thr s ! t) \<in> TV \<Longrightarrow> tv (thr x ! t) = tv (thr s ! t)"
      and to: "tpc (thr s ! t) \<in> TO \<Longrightarrow> told (thr x ! t) = told (thr s ! t)"
      and up: "UP (tpc (thr s ! t)) \<Longrightarrow> updated (thr x ! t) = updated (thr s ! t)" using TT[OF 3(1)] by (auto simp: tsim_def)
    have cx: "cpu (thr x ! t) = Some k" "tpc (thr x ! t) = tpc (thr s ! t)" using CT[OF 3(1)] Some by simp_all
    have ntu: "tpc (thr s ! t) \<in> {ReadActive, Check, Cmpxchg, Lock, Reread} \<Longrightarrow> \<not> updated (thr s ! t) \<and> \<not> updated (thr x ! t)"
      using tks[OF 3(1)] tkx[OF 3(1)] cx by (auto simp: tok_def)
    show ?thesis
    proof (cases "tpc (thr s ! t)")
      case Off
      then show ?thesis using st rs by (simp add: next_step_def)
    next
      case Loaded
      show ?thesis
      proof (cases "fixed r")
        case True
        have e: "u = enter s t k" using st rs Loaded True by (simp add: next_step_def)
        have e': "rstep r x c = Some (enter x t k)" using rx Loaded True cx by (simp add: next_step_def)
        have "sim r u (enter x t k)" unfolding e by (rule sim_enter[OF sx w 3(1) Some on]) (use Loaded in simp)
        then show ?thesis using e' by blast
      next
        case False
        have e: "u = set_pc s t ReadId" using st rs Loaded False by (simp add: next_step_def)
        have e': "rstep r x c = Some (set_pc x t ReadId)" using rx Loaded False cx by (simp add: next_step_def)
        have "sim r u (set_pc x t ReadId)" unfolding e by (rule sim_set_pc[OF sx]) (use l 3 in \<open>auto simp: TV_def TO_def UP_def\<close>)
        then show ?thesis using e' by blast
      qed
    next
      case ReadId
      define F where "F = (\<lambda>y. set_thr y t ((thr y ! t)\<lparr>tv := ids s ! vm_of t, updated := False, tpc := ReadActive\<rparr>))"
      have e: "u = F s" using st rs ReadId unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx ReadId cx E(2)  unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_thr[OF sx]) (use l 3 ReadId cx Some  in \<open>simp_all add: tsim_def TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case ReadActive
      define F where "F = (\<lambda>y. set_thr y t ((thr y ! t)\<lparr>told := active s ! k, tpc := Check\<rparr>))"
      have e: "u = F s" using st rs ReadActive unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx ReadActive cx E(3) tv[unfolded TV_def] unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_thr[OF sx]) (use l 3 ReadActive cx Some tv[unfolded TV_def] in \<open>simp_all add: tsim_def TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case Check
      define F where "F = (\<lambda>y. set_pc y t (if (\<not> check_old_nonzero r \<or> told (thr s ! t) \<noteq> ZERO) \<and> vg (tv (thr s ! t)) = gen s then Cmpxchg else Lock))"
      have e: "u = F s" using st rs Check unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx Check cx E(1) tv[unfolded TV_def] to[unfolded TO_def] unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_pc) (use sx l 3 Check cx Some tv[unfolded TV_def] to[unfolded TO_def] in \<open>simp_all add: TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case Cmpxchg
      define F where "F = (\<lambda>y. set_pc (if active s ! k = told (thr s ! t) then y\<lparr>active := (active s)[k := tv (thr s ! t)]\<rparr> else y) t (if active s ! k \<noteq> ZERO then LoadVttbr else Lock))"
      have e: "u = F s" using st rs Cmpxchg unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx Cmpxchg cx E(3) tv[unfolded TV_def] to[unfolded TO_def] ntu unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_pc) (use sx l 3 Cmpxchg cx Some tv[unfolded TV_def] to[unfolded TO_def] ntu in \<open>simp_all add: TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case Lock
      have nl: "\<not> locked s" using st rs Lock by (simp add: next_step_def split: if_splits)
      have e: "u = set_pc (s\<lparr>locked := True\<rparr>) t Reread" using st rs Lock nl by (simp add: next_step_def)
      have e': "rstep r x c = Some (set_pc (x\<lparr>locked := True\<rparr>) t Reread)" using rx Lock nl cx E by (simp add: next_step_def)
      have "sim r u (set_pc (x\<lparr>locked := True\<rparr>) t Reread)" unfolding e
        by (rule sim_set_pc) (use sx l 3 in \<open>auto simp: TV_def TO_def UP_def\<close>)
      then show ?thesis using e' by blast
    next
      case Reread
      define F where "F = (\<lambda>y. set_thr y t ((thr y ! t)\<lparr>tv := ids s ! vm_of t, tpc := (if vg (ids s ! vm_of t) = gen s then SetActive else NewVmid)\<rparr>))"
      have e: "u = F s" using st rs Reread unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx Reread cx E(1) E(2) ntu unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_thr[OF sx]) (use l 3 Reread cx Some ntu in \<open>auto simp: tsim_def TV_def TO_def UP_def split: if_splits\<close>)
      then show ?thesis using e e' by blast
    next
      case NewVmid
      have ks: "cpu (thr s ! t) = Some k" by (rule Some)
      define s0 where "s0 = set_thr s t ((thr s ! t)\<lparr>updated := True\<rparr>)"
      define v where "v = ids s0 ! vm_of t"
      define nv where "nv = \<lparr>vg = gen s0, vi = vi v\<rparr>"
      define s1 where "s1 = s0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr>"
      define s2 where "s2 = (if v \<noteq> ZERO then s1 else s0)"
      define C where "C = (v \<noteq> ZERO \<and> ((\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v) \<or> \<not> has (bitmap s0) (vi v)))"
      define x0 where "x0 = set_thr x t ((thr x ! t)\<lparr>updated := True\<rparr>)"
      define vx where "vx = ids x0 ! vm_of t"
      define nvx where "nvx = \<lparr>vg = gen x0, vi = vi vx\<rparr>"
      define x1 where "x1 = x0\<lparr>reserved := map (\<lambda>x. if x = vx then nvx else x) (reserved x0)\<rparr>"
      define x2 where "x2 = (if vx \<noteq> ZERO then x1 else x0)"
      define Cx where "Cx = (vx \<noteq> ZERO \<and> ((\<exists>k \<in> set [0..<NCPU]. reserved x0 ! k = vx) \<or> \<not> has (bitmap x0) (vi vx)))"
      have ns: "next_step r s t k = (if C then Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm_of t := nv]\<rparr>) t
                            ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
            else (case alloc_from s2 (vm_of t) (cur_idx s2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
        unfolding next_step_def Let_def NewVmid pc.case s0_def[symmetric] v_def[symmetric] nv_def[symmetric]
          s1_def[symmetric] s2_def[symmetric] C_def[symmetric] by (rule refl)
      have nX: "tpc (thr x ! t) = NewVmid" using cx NewVmid by simp
      have nx: "next_step r x t k = (if Cx then Some (set_thr (x1\<lparr>bitmap := add (bitmap x1) (vi vx), ids := (ids x1)[vm_of t := nvx]\<rparr>) t
                            ((thr x1 ! t)\<lparr>tv := nvx, tpc := SetActive\<rparr>))
            else (case alloc_from x2 (vm_of t) (cur_idx x2) of
                Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
              | None \<Rightarrow> Some (set_pc x2 t RollGen)))"
        unfolding next_step_def Let_def nX pc.case x0_def[symmetric] vx_def[symmetric] nvx_def[symmetric]
          x1_def[symmetric] x2_def[symmetric] Cx_def[symmetric] by (rule refl)
      have eq0: "ids x0 = ids s0" "gen x0 = gen s0" "reserved x0 = reserved s0" "bitmap x0 = bitmap s0" "cur_idx x0 = cur_idx s0"
        using E by (simp_all add: x0_def s0_def)
      have eqv: "vx = v" "nvx = nv" "Cx = C" using eq0 by (simp_all add: vx_def v_def nvx_def nv_def Cx_def C_def)
      have x1': "x1 = x0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr>" using eqv eq0 by (simp add: x1_def)
      have eq1: "ids x1 = ids s1" "bitmap x1 = bitmap s1" "cur_idx x2 = cur_idx s2"
        using eq0 eqv by (simp_all add: x1' s1_def x2_def s2_def)
      have ns': "rstep r s c = (if C then Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm_of t := nv]\<rparr>) t ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
          else (case alloc_from s2 (vm_of t) (cur_idx s2) of
            Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)) | None \<Rightarrow> Some (set_pc s2 t RollGen)))"
        using rs NewVmid ns by simp
      have nx': "rstep r x c = (if C then Some (set_thr (x1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm_of t := nv]\<rparr>) t ((thr x1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
          else (case alloc_from x2 (vm_of t) (cur_idx s2) of
            Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)) | None \<Rightarrow> Some (set_pc x2 t RollGen)))"
        using rx NewVmid nx eqv eq1 by simp
      have ts0: "tsim ((thr s ! t)\<lparr>updated := True\<rparr>) ((thr x ! t)\<lparr>updated := True\<rparr>)"
        using cx Some NewVmid by (simp add: tsim_def TV_def TO_def UP_def)
      have s0: "sim r s0 x0" unfolding s0_def x0_def by (rule sim_set_thr[OF sx _ ts0]) (use l 3 in simp_all)
      have s1: "sim r s1 x1" using s0 by (simp add: s1_def x1')
      have s2: "sim r s2 x2" using s0 s1 eqv by (simp add: s2_def x2_def)
      have th: "thr s1 = thr s0" "thr s2 = thr s0" "thr x1 = thr x0" "thr x2 = thr x0" "length (thr s0) = 5"
        "thr s0 ! t = (thr s ! t)\<lparr>updated := True\<rparr>" "thr x0 ! t = (thr x ! t)\<lparr>updated := True\<rparr>"
        using l 3 E(9) eqv by (simp_all add: s1_def x1' s2_def x2_def s0_def x0_def set_thr_def)
      show ?thesis
      proof (cases C)
        case True
        have "sim r (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm_of t := nv]\<rparr>) t ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
                    (set_thr (x1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm_of t := nv]\<rparr>) t ((thr x1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))"
          by (rule sim_set_thr) (use s1 th 3 cx Some in \<open>auto simp: tsim_def TV_def TO_def UP_def\<close>)
        then show ?thesis using ns' nx' True st by auto
      next
        case False
        show ?thesis
        proof (cases "alloc_from s2 (vm_of t) (cur_idx s2)")
          case None
          have nA: "alloc_from x2 (vm_of t) (cur_idx s2) = None" using sim_alloc_none[OF s2] None by simp
          have "sim r (set_pc s2 t RollGen) (set_pc x2 t RollGen)"
            by (rule sim_set_pc[OF s2]) (use th 3 in \<open>auto simp: TV_def TO_def UP_def\<close>)
          then show ?thesis using ns' nx' False None nA st by auto
        next
          case (Some a)
          then obtain s3 w where a: "alloc_from s2 (vm_of t) (cur_idx s2) = Some (s3, w)" by (cases a) auto
          obtain x3 where ax: "alloc_from x2 (vm_of t) (cur_idx s2) = Some (x3, w)" and s3: "sim r s3 x3"
            using sim_alloc[OF s2 a] by blast
          have t3: "thr s3 = thr s0" "thr x3 = thr x0" using alloc_thr[OF a] alloc_thr[OF ax] th by simp_all
          have "sim r (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)) (set_thr x3 t ((thr x3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))"
            by (rule sim_set_thr[OF s3]) (use t3 th 3 cx ks in \<open>auto simp: tsim_def TV_def TO_def UP_def\<close>)
          then show ?thesis using ns' nx' False a ax st by auto
        qed
      qed
    next
      case RollGen
      define F where "F = (\<lambda>y. set_pc (y\<lparr>gen := gen s + 1, bitmap := 0\<rparr>) t (RollFlush 0))"
      have e: "u = F s" using st rs RollGen unfolding F_def by simp
      have e': "rstep r x c = Some (F x)" using rx RollGen unfolding F_def by simp
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_pc) (use sx l 3 up RollGen in \<open>auto simp: TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case (RollFlush m)
      then show ?thesis using st rs by (simp add: next_step_def)
    next
      case RollTlbi
      define s1 where "s1 = (if tlbi_on_rollover r then s\<lparr>tlb := replicate NCPU 0\<rparr> else s)"
      define x1 where "x1 = (if tlbi_on_rollover r then x\<lparr>tlb := replicate NCPU 0\<rparr> else x)"
      obtain s2 w where a: "alloc_from s1 (vm_of t) 1 = Some (s2, w)"
        and e: "u = set_thr s2 t ((thr s2 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)"
        using st rs RollTlbi by (auto simp: next_step_def Let_def s1_def split: option.splits)
      have s1: "sim r s1 x1" using sx by (simp add: s1_def x1_def)
      obtain x2 where ax: "alloc_from x1 (vm_of t) 1 = Some (x2, w)" and s2: "sim r s2 x2" using sim_alloc[OF s1 a] by blast
      have e': "rstep r x c = Some (set_thr x2 t ((thr x2 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))"
        using rx RollTlbi cx ax by (simp add: next_step_def Let_def x1_def[symmetric])
      have t2: "thr s2 = thr s" using alloc_thr[OF a] by (simp add: s1_def)
      have ts: "tsim (thr s2 ! t) (thr x2 ! t)" using sim_eqs(16)[OF s2] t2 l 3 by simp
      have "sim r u (set_thr x2 t ((thr x2 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))" unfolding e
        by (rule sim_set_thr[OF s2]) (use t2 l 3 ts RollTlbi Some in \<open>auto simp: tsim_def TV_def TO_def UP_def\<close>)
      then show ?thesis using e' by blast
    next
      case SetActive
      define F where "F = (\<lambda>y. set_pc (y\<lparr>active := (active s)[k := tv (thr s ! t)], locked := False\<rparr>) t LoadVttbr)"
      have e: "u = F s" using st rs SetActive unfolding F_def by (simp add: next_step_def Let_def)
      have e': "rstep r x c = Some (F x)" using rx SetActive cx E(3) tv[unfolded TV_def] up[unfolded UP_def] unfolding F_def by (simp add: next_step_def Let_def)
      have "sim r (F s) (F x)" unfolding F_def
        by (rule sim_set_pc) (use sx l 3 SetActive cx Some tv[unfolded TV_def] up[unfolded UP_def] in \<open>simp_all add: TV_def TO_def UP_def\<close>)
      then show ?thesis using e e' by blast
    next
      case LoadVttbr
      have uq: "updated (thr x ! t) = updated (thr s ! t)" using up LoadVttbr by (simp add: UP_def)
      define s1 where "s1 = (if fixed r \<or> updated (thr s ! t) then s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr> else s)"
      define x1 where "x1 = (if fixed r \<or> updated (thr s ! t) then x\<lparr>vttbr := (vttbr x)[k := ids s ! vm_of t]\<rparr> else x)"
      have e: "u = (if fixed r then set_pc s1 t Loaded else enter s1 t k)"
        using st rs LoadVttbr by (cases "fixed r"; cases "updated (thr s ! t)") (simp_all add: next_step_def s1_def Let_def)
      have e': "rstep r x c = Some (if fixed r then set_pc x1 t Loaded else enter x1 t k)"
        using rx LoadVttbr cx E(2) uq by (cases "fixed r"; cases "updated (thr s ! t)") (simp_all add: next_step_def x1_def Let_def)
      have ts: "tsim ((thr s ! t)\<lparr>tpc := Loaded\<rparr>) ((thr x ! t)\<lparr>tpc := Loaded\<rparr>)" using cx Some by (simp add: tsim_def TV_def TO_def UP_def)
      show ?thesis
      proof (cases "fixed r")
        case True
        have "sim r (set_thr (s\<lparr>vttbr := (vttbr s)[k := ids s ! vm_of t]\<rparr>) t ((thr s ! t)\<lparr>tpc := Loaded\<rparr>))
                    (set_thr (x\<lparr>vttbr := (vttbr x)[k := ids s ! vm_of t]\<rparr>) t ((thr x ! t)\<lparr>tpc := Loaded\<rparr>))"
          by (rule sim_set_thr_vttbr[OF sx _ ts]) (use l 3 k Some in simp_all)
        then show ?thesis using e e' True by (simp add: s1_def x1_def set_pc_def)
      next
        case False
        have s1: "sim r s1 x1" using sim_vttbr[OF sx, of k "ids s ! vm_of t"] sx l k by (simp add: s1_def x1_def)
        have w1: "wf s1" using w by (simp add: s1_def wf_def)
        have t1: "thr s1 = thr s" by (simp add: s1_def)
        have "sim r (enter s1 t k) (enter x1 t k)" by (rule sim_enter[OF s1 w1 3(1)]) (use Some on t1 False in simp_all)
        then show ?thesis using e e' False by simp
      qed
    next
      case Guest
      have e: "u = set_pc s t Loaded" using st rs Guest by (simp add: next_step_def)
      have e': "rstep r x c = Some (set_pc x t Loaded)" using rx Guest cx by (simp add: next_step_def)
      have "sim r u (set_pc x t Loaded)" unfolding e by (rule sim_set_pc[OF sx]) (use l 3 Guest in \<open>auto simp: TV_def TO_def UP_def\<close>)
      then show ?thesis using e' by blast
    qed
  qed
qed

end
