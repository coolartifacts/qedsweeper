(* Virtual timer and interrupts of three VMs, the third a driver VM (src/models/irq.rs).
   The rules for saving timer, mask and list-register state follow seL4's VM code. Timer values of
   any size: the checker runs with the values 0, 1 and 2 (AnyValue.thy), and sep_any_sound holds for
   every nonzero value a VM sets. Setting the timer to the value it already has leaves the state as
   it is (a refused step would do the same). *)

theory Irq
  imports AnyValue
begin

record vcpu =
  timer :: nat
  masked :: bool
  lr :: bool

record state =
  running :: nat
  hw :: vcpu
  saved :: "vcpu list"
  vmm_event :: "bool list"
  dev_pending :: bool
  dev_note :: bool
  interrupted :: "bool list"

record rules =
  timer_switch :: bool   \<comment> \<open>H-timer: save and restore the timer at a switch\<close>
  mask_switch :: bool    \<comment> \<open>H-mask: save and restore the interrupt mask\<close>
  lr_switch :: bool      \<comment> \<open>H-lr: save and restore the list register\<close>
  only_running :: bool   \<comment> \<open>a device interrupt waits until the driver VM runs\<close>

definition all_rules :: rules where
  "all_rules = \<lparr>timer_switch = True, mask_switch = True, lr_switch = True, only_running = True\<rparr>"

datatype cmd = Switch nat | SetTimer nat nat | StopTimer nat | Fire | Ack nat | Eoi nat | DeviceIrq | DriverAck
datatype party = Vm nat | Scheduler | Clock

definition D :: nat where "D = 2"

definition vc0 :: vcpu where "vc0 = \<lparr>timer = 0, masked = False, lr = False\<rparr>"

definition init :: state where
  "init = \<lparr>running = 0, hw = vc0, saved = [vc0, vc0, vc0], vmm_event = [False, False, False],
     dev_pending = False, dev_note = False, interrupted = [False, False, False]\<rparr>"

definition cmds :: "cmd list" where
  "cmds = [Fire, DeviceIrq, DriverAck] @
     concat (map (\<lambda>v. [Switch v, SetTimer v 1, SetTimer v 2, StopTimer v, Ack v, Eoi v]) [0, 1, 2])"

definition switch :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> state" where
  "switch r s nx = (let cur = running s; h = hw s; sv = saved s; old = sv ! cur; nw = sv ! nx;
     sv' = sv[cur := \<lparr>timer = if timer_switch r then timer h else timer old,
                      masked = if mask_switch r then masked h else masked old,
                      lr = if lr_switch r then lr h else lr old\<rparr>];
     h' = \<lparr>timer = if timer_switch r then timer nw else timer h,
           masked = if mask_switch r then masked nw else masked h,
           lr = if lr_switch r then lr nw else lr h\<rparr>;
     s' = s\<lparr>saved := sv', hw := h', running := nx\<rparr> in
     if nx = D \<and> dev_pending s then s'\<lparr>dev_pending := False, dev_note := True, interrupted := (interrupted s)[D := True]\<rparr>
     else s')"

fun step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s (Switch v) = (if running s = v then None else Some (switch r s v))"
| "step r s (SetTimer v x) = (if running s \<noteq> v then None
     else Some (s\<lparr>hw := (hw s)\<lparr>timer := x\<rparr>\<rparr>))"
| "step r s (StopTimer v) = (if running s \<noteq> v \<or> timer (hw s) = 0 then None
     else Some (s\<lparr>hw := (hw s)\<lparr>timer := 0\<rparr>\<rparr>))"
| "step r s Fire = (if timer (hw s) = 0 \<or> masked (hw s) then None
     else Some (s\<lparr>hw := (hw s)\<lparr>masked := True\<rparr>, vmm_event := (vmm_event s)[running s := True],
                  interrupted := (interrupted s)[running s := True]\<rparr>))"
| "step r s (Ack v) = (if running s \<noteq> v \<or> \<not> vmm_event s ! v then None
     else Some (s\<lparr>vmm_event := (vmm_event s)[v := False], hw := (hw s)\<lparr>masked := False, lr := True\<rparr>\<rparr>))"
| "step r s (Eoi v) = (if running s \<noteq> v \<or> \<not> lr (hw s) then None
     else Some (s\<lparr>hw := (hw s)\<lparr>lr := False\<rparr>\<rparr>))"
| "step r s DeviceIrq = (if dev_pending s \<or> dev_note s then None
     else if only_running r \<and> running s \<noteq> D then Some (s\<lparr>dev_pending := True\<rparr>)
     else Some (s\<lparr>dev_note := True, interrupted := (interrupted s)[running s := True]\<rparr>))"
| "step r s DriverAck = (if running s \<noteq> D \<or> \<not> dev_note s then None else Some (s\<lparr>dev_note := False\<rparr>))"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (Switch _) = Scheduler"
| "actor Fire = Clock"
| "actor (SetTimer v _) = Vm v" | "actor (StopTimer v) = Vm v" | "actor (Ack v) = Vm v" | "actor (Eoi v) = Vm v"
| "actor DeviceIrq = Vm D" | "actor DriverAck = Vm D"

text \<open>What a VM sees of its own timer and list register: the hardware while it runs, else the saved copy.\<close>
definition own :: "state \<Rightarrow> nat \<Rightarrow> nat \<times> bool" where
  "own s v = (if running s = v then (timer (hw s), lr (hw s)) else (timer (saved s ! v), lr (saved s ! v)))"

fun view :: "party \<Rightarrow> state \<Rightarrow> bool \<times> nat \<times> bool \<times> bool \<times> bool \<times> bool" where
  "view (Vm v) s = (running s = v, fst (own s v), snd (own s v), vmm_event s ! v, interrupted s ! v, v = D \<and> dev_note s)"
| "view Scheduler s = (running s = 0, running s, False, False, False, False)"
| "view Clock s = (False, 0, False, False, False, False)"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where
  "flows a b \<longleftrightarrow> a = b \<or> a = Scheduler \<or> a = Clock"

section \<open>Keys (not trusted)\<close>

definition dvc :: "vcpu \<Rightarrow> nat list" where "dvc v = [timer v, dbool (masked v), dbool (lr v)]"
definition gvc :: "nat list \<Rightarrow> nat \<Rightarrow> vcpu" where
  "gvc d i = \<lparr>timer = dnth d i, masked = gbool (dnth d (i + 1)), lr = gbool (dnth d (i + 2))\<rparr>"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack ([running s] @ dvc (hw s) @ concat (map dvc (saved s)) @ map dbool (vmm_event s) @
                 [dbool (dev_pending s), dbool (dev_note s)] @ map dbool (interrupted s))"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 21 k; bs = (\<lambda>i. map (\<lambda>j. gbool (dnth d (i + j))) [0, 1, 2]) in
     \<lparr>running = dnth d 0, hw = gvc d 1, saved = [gvc d 4, gvc d 7, gvc d 10], vmm_event = bs 13,
      dev_pending = gbool (dnth d 16), dev_note = gbool (dnth d 17), interrupted = bs 18\<rparr>)"

section \<open>Checks\<close>

text \<open>What the step needs of a state, whatever its values; the checker tests it in every state.\<close>
definition wf :: "state \<Rightarrow> bool" where
  "wf s \<longleftrightarrow> running s < 3 \<and> length (saved s) = 3"

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sepw_check init cmds (step r) flows actor view wf dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init (step r) cs) = view u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sepw_check_sound)

section \<open>Values of any size\<close>

definition K :: "nat set" where "K = {0}"

interpretation lab: labels K 1 2 by standard (auto simp: K_def)

definition ren :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "ren a = cls K 1 2 a"

lemma ren_0 [simp]: "ren a 0 = 0" and ren_eq0 [simp]: "ren a x = 0 \<longleftrightarrow> x = 0"
  and ren_nz: "x \<noteq> 0 \<Longrightarrow> ren a x \<in> {1, 2}"
  by (auto simp: ren_def cls_def K_def)

lemma ren_sep: "(\<forall>a. ren a x = ren a y) \<Longrightarrow> x = y"
  unfolding ren_def by (rule lab.h_sep)

definition rv :: "nat \<Rightarrow> vcpu \<Rightarrow> vcpu" where "rv a v = v\<lparr>timer := ren a (timer v)\<rparr>"

definition rs :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "rs a s = s\<lparr>hw := rv a (hw s), saved := map (rv a) (saved s)\<rparr>"

fun rc :: "nat \<Rightarrow> cmd \<Rightarrow> cmd" where
  "rc a (SetTimer v x) = SetTimer v (ren a x)"
| "rc a c = c"

definition real :: "cmd \<Rightarrow> bool" where
  "real c \<longleftrightarrow> c \<in> set cmds \<or> (\<exists>v x. c = SetTimer v x \<and> v < 3 \<and> x \<noteq> 0)"

lemma rv_simps [simp]: "timer (rv a v) = ren a (timer v)" "masked (rv a v) = masked v" "lr (rv a v) = lr v"
  "rv a \<lparr>timer = t, masked = m, lr = l\<rparr> = \<lparr>timer = ren a t, masked = m, lr = l\<rparr>"
  "rv a (v\<lparr>masked := m\<rparr>) = (rv a v)\<lparr>masked := m\<rparr>" "rv a (v\<lparr>lr := l\<rparr>) = (rv a v)\<lparr>lr := l\<rparr>"
  "rv a (v\<lparr>masked := m, lr := l\<rparr>) = (rv a v)\<lparr>masked := m, lr := l\<rparr>"
  by (simp_all add: rv_def)

lemma rs_simps [simp]: "running (rs a s) = running s" "hw (rs a s) = rv a (hw s)" "saved (rs a s) = map (rv a) (saved s)"
  "vmm_event (rs a s) = vmm_event s" "dev_pending (rs a s) = dev_pending s" "dev_note (rs a s) = dev_note s"
  "interrupted (rs a s) = interrupted s"
  by (simp_all add: rs_def)

lemma wf_rs [simp]: "wf (rs a s) = wf s"
  by (simp add: wf_def)

lemma switch_rs:
  assumes "wf s" "v < 3"
  shows "switch r (rs a s) v = rs a (switch r s v)"
proof -
  have l: "running s < length (saved s)" "v < length (saved s)" using assms by (auto simp: wf_def)
  show ?thesis
    using l by (cases "timer_switch r"; cases "mask_switch r"; cases "lr_switch r")
      (simp_all add: switch_def Let_def rs_def rv_def map_update)
qed

lemma edge:
  assumes w: "wf s" and c: "real c"
  shows "step r (rs a s) (rc a c) = map_option (rs a) (step r s c)"
proof (cases c)
  case (Switch v)
  then have "v < 3" using c by (auto simp: real_def cmds_def)
  then show ?thesis using Switch switch_rs[OF w] by simp
next
  case (SetTimer v x) then show ?thesis by (simp add: rs_def rv_def)
next
  case (StopTimer v) then show ?thesis by (simp add: rs_def rv_def)
next
  case Fire then show ?thesis by (simp add: rs_def rv_def)
next
  case (Ack v) then show ?thesis by (simp add: rs_def rv_def)
next
  case (Eoi v) then show ?thesis by (simp add: rs_def rv_def)
next
  case DeviceIrq then show ?thesis by (simp add: rs_def)
next
  case DriverAck then show ?thesis by (simp add: rs_def)
qed

lemma rc_cover: "real c \<Longrightarrow> rc a c \<in> set cmds"
proof (cases c)
  case (SetTimer v x)
  assume "real c"
  then have "v < 3" "x \<noteq> 0" using SetTimer by (auto simp: real_def cmds_def)
  then show ?thesis using SetTimer ren_nz[of x a] by (auto simp: cmds_def)
qed (auto simp: real_def)

lemma actor_rc [simp]: "actor (rc a c) = actor c"
  by (cases c) simp_all

definition obs :: "party \<Rightarrow> bool" where "obs u \<longleftrightarrow> (\<forall>v. u = Vm v \<longrightarrow> v < 3)"

lemma view_sep:
  assumes "obs u" "wf s" "wf t" "\<forall>a. view u (rs a s) = view u (rs a t)"
  shows "view u s = view u t"
proof (cases u)
  case (Vm v)
  then have l: "v < length (saved s)" "v < length (saved t)" using assms(1-3) by (auto simp: obs_def wf_def)
  have own: "own (rs a x) v = (ren a (fst (own x v)), snd (own x v))" if "v < length (saved x)" for a x
    using that by (simp add: own_def)
  have "\<forall>a. ren a (fst (own s v)) = ren a (fst (own t v))"
    using assms(4) Vm own l by simp
  then have "fst (own s v) = fst (own t v)" by (rule ren_sep)
  then show ?thesis using assms(4) Vm own l by simp
qed (use assms(4) in simp_all)

text \<open>For every nonzero timer value the VMs set, in any order.\<close>
theorem sep_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> obs u \<Longrightarrow> \<forall>c \<in> set cs. real c \<Longrightarrow>
   view u (run init (step r) cs) = view u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def
proof (rule sep_any[where rs = rs and rc = rc and real = real])
  show "\<And>a. rs a init = init" by (simp add: init_def rs_def rv_def vc0_def)
  show "\<And>a c. real c \<Longrightarrow> rc a c \<in> set cmds" by (rule rc_cover)
  show "\<And>a s c. wf s \<Longrightarrow> real c \<Longrightarrow> step r (rs a s) (rc a c) = map_option (rs a) (step r s c)" by (rule edge)
qed (auto intro: view_sep)

end
