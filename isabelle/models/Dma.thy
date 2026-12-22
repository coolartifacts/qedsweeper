(* A driver with DMA and a pod page (src/models/dma.rs). *)

theory Dma
  imports Sweep
begin

datatype party = Pod | Driver
datatype page = PodPage | DriverPage
datatype cmd = PodWrite nat | DriverWrite nat | DmaRead page | DmaWrite page

record state =
  pod_page :: nat
  driver_page :: nat

text \<open>smmu: the SMMU lets the device reach only the driver's page (H-smmu).\<close>
definition allows :: "bool \<Rightarrow> page \<Rightarrow> bool" where
  "allows smmu p \<longleftrightarrow> \<not> smmu \<or> p = DriverPage"

fun cell :: "state \<Rightarrow> page \<Rightarrow> nat" where
  "cell s PodPage = pod_page s" | "cell s DriverPage = driver_page s"

fun set_cell :: "state \<Rightarrow> page \<Rightarrow> nat \<Rightarrow> state" where
  "set_cell s PodPage v = s\<lparr>pod_page := v\<rparr>" | "set_cell s DriverPage v = s\<lparr>driver_page := v\<rparr>"

definition init :: state where "init = \<lparr>pod_page = 0, driver_page = 0\<rparr>"

definition cmds :: "cmd list" where
  "cmds = [PodWrite 0, DriverWrite 0, PodWrite 1, DriverWrite 1,
           DmaRead PodPage, DmaWrite PodPage, DmaRead DriverPage, DmaWrite DriverPage]"

fun step :: "bool \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step smmu s (PodWrite v) = Some (s\<lparr>pod_page := v\<rparr>)"
| "step smmu s (DriverWrite v) = Some (s\<lparr>driver_page := v\<rparr>)"
| "step smmu s (DmaRead p) = (if allows smmu p then Some (s\<lparr>driver_page := cell s p\<rparr>) else None)"
| "step smmu s (DmaWrite p) = (if allows smmu p then Some (set_cell s p (driver_page s)) else None)"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (PodWrite _) = Pod" | "actor _ = Driver"

fun view :: "party \<Rightarrow> state \<Rightarrow> nat" where
  "view Pod s = pod_page s" | "view Driver s = driver_page s"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where "flows a b \<longleftrightarrow> a = b"

definition enc :: "state \<Rightarrow> integer" where "enc s = pack [pod_page s, driver_page s]"
definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 2 k in \<lparr>pod_page = dnth d 0, driver_page = dnth d 1\<rparr>)"

definition sep :: "bool \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep smmu = sep_check init cmds (step smmu) flows actor view dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep smmu u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init (step smmu) cs) = view u (run init (step smmu) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

end
