(* A driver with DMA and a pod page (src/models/dma.rs). Page contents of any size: the
   checker runs with the values 0, 1 and 2 (AnyValue.thy), and sep_any_sound holds for all. *)

theory Dma
  imports AnyValue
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
  "cmds = [PodWrite 0, DriverWrite 0, PodWrite 1, DriverWrite 1, PodWrite 2, DriverWrite 2,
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
  "sep smmu = sepw_check init cmds (step smmu) flows actor view (\<lambda>_. True) dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep smmu u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view u (run init (step smmu) cs) = view u (run init (step smmu) (purge flows actor u cs))"
  unfolding sep_def by (rule sepw_check_sound)

section \<open>Values of any size\<close>

definition K :: "nat set" where "K = {0}"

interpretation lab: labels K 1 2 by standard (auto simp: K_def)

definition rs :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "rs a s = \<lparr>pod_page = cls K 1 2 a (pod_page s), driver_page = cls K 1 2 a (driver_page s)\<rparr>"

fun rc :: "nat \<Rightarrow> cmd \<Rightarrow> cmd" where
  "rc a (PodWrite v) = PodWrite (cls K 1 2 a v)"
| "rc a (DriverWrite v) = DriverWrite (cls K 1 2 a v)"
| "rc a c = c"

lemma rs_simps [simp]: "pod_page (rs a s) = cls K 1 2 a (pod_page s)" "driver_page (rs a s) = cls K 1 2 a (driver_page s)"
  by (simp_all add: rs_def)

lemma cell_rs [simp]: "cell (rs a s) p = cls K 1 2 a (cell s p)"
  by (cases p) simp_all

lemma set_cell_rs [simp]: "set_cell (rs a s) p (cls K 1 2 a v) = rs a (set_cell s p v)"
  by (cases p) (simp_all add: rs_def)

lemma edge: "step smmu (rs a s) (rc a c) = map_option (rs a) (step smmu s c)"
proof (cases c)
  case (DmaRead p) then show ?thesis by (cases p) (simp_all add: rs_def)
next
  case (DmaWrite p) then show ?thesis by (cases p) (simp_all add: rs_def)
qed (simp_all add: rs_def)

lemma actor_rc [simp]: "actor (rc a c) = actor c"
  by (cases c) simp_all

lemma cls_012: "cls K 1 2 a v \<in> {0, 1, 2}"
  by (simp add: cls_def K_def)

lemma rc_cover: "rc a c \<in> set cmds"
proof (cases c)
  case (PodWrite v) then show ?thesis using cls_012[of a v] by (auto simp: cmds_def)
next
  case (DriverWrite v) then show ?thesis using cls_012[of a v] by (auto simp: cmds_def)
next
  case (DmaRead p) then show ?thesis by (cases p) (simp_all add: cmds_def)
next
  case (DmaWrite p) then show ?thesis by (cases p) (simp_all add: cmds_def)
qed

text \<open>For any page contents written by the pod and the driver, in any order.\<close>
theorem sep_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep smmu u n i ks \<Longrightarrow>
   view u (run init (step smmu) cs) = view u (run init (step smmu) (purge flows actor u cs))"
  unfolding sep_def
proof (rule sep_any[where rs = rs and rc = rc and real = "\<lambda>_. True"])
  show "\<And>a. rs a init = init" by (simp add: init_def rs_def K_def cls_def)
  show "\<And>s t. True \<Longrightarrow> True \<Longrightarrow> (\<forall>a. view u (rs a s) = view u (rs a t)) \<Longrightarrow> view u s = view u t"
    by (cases u) (auto intro: lab.h_sep)
  show "\<And>a c. True \<Longrightarrow> rc a c \<in> set cmds" by (rule rc_cover)
qed (simp_all add: edge)


end
