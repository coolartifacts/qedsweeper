(* Virtual timer and interrupts of three VMs, the third a driver VM (src/models/irq.rs).
   The rules for saving timer, mask and list-register state follow seL4's VM code. *)

theory Irq
  imports Sweep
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
| "step r s (SetTimer v x) = (if running s \<noteq> v \<or> timer (hw s) = x then None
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

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sep_check init cmds (step r) flows actor view dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init (step r) cs) = view u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

end
