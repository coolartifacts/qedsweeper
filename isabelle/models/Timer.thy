(* The virtual timer of two VMs on one core (src/models/vtimer.rs).
   The model is the specification: it is reviewed, not proven. *)

theory Timer
  imports Sweep
begin

datatype vm = A | B
datatype party = PA | PB | Sched
datatype cmd = Arm vm | Fire vm | Ack vm | Switch

record state =
  running :: vm
  armed :: "bool list"
  loaded :: vm
  fault :: "bool list"

fun vi :: "vm \<Rightarrow> nat" where "vi A = 0" | "vi B = 1"
fun other :: "vm \<Rightarrow> vm" where "other A = B" | "other B = A"
fun pv :: "vm \<Rightarrow> party" where "pv A = PA" | "pv B = PB"

definition init :: state where
  "init = \<lparr>running = A, armed = [False, False], loaded = A, fault = [False, False]\<rparr>"

definition cmds :: "cmd list" where
  "cmds = [Switch, Arm A, Fire A, Ack A, Arm B, Fire B, Ack B]"

text \<open>off: the VM manager turns the timer of the VM that stops off at a switch (H-timer).\<close>
fun step :: "bool \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step off s (Arm v) = (if running s \<noteq> v then None else Some (s\<lparr>armed := (armed s)[vi v := True], loaded := v\<rparr>))"
| "step off s Switch = (let r = other (running s) in Some (s\<lparr>running := r, loaded := (if off then r else loaded s)\<rparr>))"
| "step off s (Fire v) = (if loaded s \<noteq> v \<or> \<not> armed s ! vi v then None
     else Some (s\<lparr>armed := (armed s)[vi v := False], fault := (fault s)[vi (running s) := True]\<rparr>))"
| "step off s (Ack v) = (if fault s ! vi v then Some (s\<lparr>fault := (fault s)[vi v := False]\<rparr>) else None)"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (Arm v) = pv v" | "actor (Fire v) = pv v" | "actor (Ack v) = pv v" | "actor Switch = Sched"

fun view :: "party \<Rightarrow> state \<Rightarrow> bool \<times> bool \<times> bool" where
  "view PA s = (running s = A, armed s ! 0, fault s ! 0)"
| "view PB s = (running s = B, armed s ! 1, fault s ! 1)"
| "view Sched s = (running s = A, False, False)"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where
  "flows a b \<longleftrightarrow> a = b \<or> a = Sched"

section \<open>Keys (not trusted)\<close>

definition dvm :: "vm \<Rightarrow> nat" where "dvm v = vi v"
definition gvm :: "nat \<Rightarrow> vm" where "gvm d = (if d = 0 then A else B)"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack ([dvm (running s)] @ map dbool (armed s) @ [dvm (loaded s)] @ map dbool (fault s))"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 6 k in \<lparr>running = gvm (dnth d 0), armed = [gbool (dnth d 1), gbool (dnth d 2)],
     loaded = gvm (dnth d 3), fault = [gbool (dnth d 4), gbool (dnth d 5)]\<rparr>)"

section \<open>Checks\<close>

definition sep :: "bool \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep off = sep_check init cmds (step off) flows actor view dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep off u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init (step off) cs) = view u (run init (step off) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

end
