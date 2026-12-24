(* DMA with any number of pods, each with its own page, and one driver (src/models/dma.rs has one
   pod). The checker ran the model with one pod (Dma.thy); the cutoff (Cutoff.thy) keeps the
   observing pod and the driver and drops the other pods. With Dma.sep_any_sound: any number of
   pods and page contents of any size. *)

theory DmaMany
  imports Dma Cutoff
begin

datatype nparty = NPod nat | NDriver
datatype npage = NPodPage nat | NDriverPage
datatype ncmd = NPodWrite nat nat | NDriverWrite nat | NDmaRead npage | NDmaWrite npage

record nstate =
  pages :: "nat \<Rightarrow> nat"
  drv :: nat

definition nallows :: "bool \<Rightarrow> npage \<Rightarrow> bool" where
  "nallows smmu p \<longleftrightarrow> \<not> smmu \<or> p = NDriverPage"

fun ncell :: "nstate \<Rightarrow> npage \<Rightarrow> nat" where
  "ncell s (NPodPage j) = pages s j" | "ncell s NDriverPage = drv s"

fun nset_cell :: "nstate \<Rightarrow> npage \<Rightarrow> nat \<Rightarrow> nstate" where
  "nset_cell s (NPodPage j) v = s\<lparr>pages := (pages s)(j := v)\<rparr>"
| "nset_cell s NDriverPage v = s\<lparr>drv := v\<rparr>"

definition ninit :: nstate where "ninit = \<lparr>pages = (\<lambda>_. 0), drv = 0\<rparr>"

fun nstep :: "bool \<Rightarrow> nstate \<Rightarrow> ncmd \<Rightarrow> nstate option" where
  "nstep smmu s (NPodWrite j v) = Some (s\<lparr>pages := (pages s)(j := v)\<rparr>)"
| "nstep smmu s (NDriverWrite v) = Some (s\<lparr>drv := v\<rparr>)"
| "nstep smmu s (NDmaRead p) = (if nallows smmu p then Some (s\<lparr>drv := ncell s p\<rparr>) else None)"
| "nstep smmu s (NDmaWrite p) = (if nallows smmu p then Some (nset_cell s p (drv s)) else None)"

fun nactor :: "ncmd \<Rightarrow> nparty" where
  "nactor (NPodWrite j _) = NPod j" | "nactor _ = NDriver"

fun nview :: "nparty \<Rightarrow> nstate \<Rightarrow> nat" where
  "nview (NPod j) s = pages s j" | "nview NDriver s = drv s"

definition nflows :: "nparty \<Rightarrow> nparty \<Rightarrow> bool" where "nflows a b \<longleftrightarrow> a = b"

section \<open>Keep pod i and the driver\<close>

definition proj :: "nat \<Rightarrow> nstate \<Rightarrow> state" where
  "proj i s = \<lparr>pod_page = pages s i, driver_page = drv s\<rparr>"

fun mpage :: "nat \<Rightarrow> npage \<Rightarrow> page option" where
  "mpage i (NPodPage j) = (if j = i then Some PodPage else None)"
| "mpage i NDriverPage = Some DriverPage"

fun mc :: "nat \<Rightarrow> ncmd \<Rightarrow> cmd option" where
  "mc i (NPodWrite j v) = (if j = i then Some (PodWrite v) else None)"
| "mc i (NDriverWrite v) = Some (DriverWrite v)"
| "mc i (NDmaRead p) = map_option DmaRead (mpage i p)"
| "mc i (NDmaWrite p) = map_option DmaWrite (mpage i p)"

text \<open>With the SMMU, the device cannot reach a pod's page, so a dropped pod's page never reaches
  the driver. Without it, the cutoff fails, as it should: separation fails already with one pod.\<close>
interpretation cut: cutoff ninit "nstep True" init "step True" "proj i" "mc i"
proof
  show "proj i ninit = init" by (simp add: proj_def ninit_def init_def)
next
  fix c d s
  assume "mc i c = Some d"
  then show "step True (proj i s) d = map_option (proj i) (nstep True s c)"
  proof (cases c)
    case (NDmaRead p) with \<open>mc i c = Some d\<close> show ?thesis
      by (cases p) (auto simp: proj_def allows_def nallows_def split: if_splits)
  next
    case (NDmaWrite p) with \<open>mc i c = Some d\<close> show ?thesis
      by (cases p) (auto simp: proj_def allows_def nallows_def split: if_splits)
  qed (auto simp: proj_def split: if_splits)
next
  fix c s t
  assume "mc i c = None" "nstep True s c = Some t"
  then show "proj i t = proj i s"
  proof (cases c)
    case (NDmaRead p) with \<open>mc i c = None\<close> \<open>nstep True s c = Some t\<close> show ?thesis
      by (cases p) (auto simp: nallows_def split: if_splits)
  next
    case (NDmaWrite p) with \<open>mc i c = None\<close> \<open>nstep True s c = Some t\<close> show ?thesis
      by (cases p) (auto simp: nallows_def split: if_splits)
  qed (auto simp: proj_def split: if_splits)
qed

text \<open>The checker's two lists (observer Pod and observer Driver, one pod) give separation for
  any number of pods, any observer, any page contents and any order of commands.\<close>
theorem sep_many_sound:
  assumes pod: "0 < n" "\<forall>k < n. sep True Pod n k kp"
    and driver: "0 < n'" "\<forall>k < n'. sep True Driver n' k kd"
  shows "nview u (run ninit (nstep True) cs) = nview u (run ninit (nstep True) (purge nflows nactor u cs))"
proof (cases u)
  case (NPod i)
  show ?thesis unfolding NPod
  proof (rule cut.sep_cut[where i = i and u' = Pod and viewS = view and flowsS = flows and actorS = actor])
    show "\<And>ds. view Pod (run init (step True) ds) = view Pod (run init (step True) (purge flows actor Pod ds))"
      using pod by (rule sep_any_sound)
    show "\<And>s. nview (NPod i) s = view Pod (proj i s)" by (simp add: proj_def)
    show "\<And>c d. mc i c = Some d \<Longrightarrow> nflows (nactor c) (NPod i) \<longleftrightarrow> flows (actor d) Pod"
      subgoal for c d by (cases c; cases "case c of NDmaRead p \<Rightarrow> p | NDmaWrite p \<Rightarrow> p | _ \<Rightarrow> NDriverPage")
        (auto simp: nflows_def flows_def split: if_splits)
      done
  qed
next
  case NDriver
  show ?thesis unfolding NDriver
  proof (rule cut.sep_cut[where i = 0 and u' = Driver and viewS = view and flowsS = flows and actorS = actor])
    show "\<And>ds. view Driver (run init (step True) ds) = view Driver (run init (step True) (purge flows actor Driver ds))"
      using driver by (rule sep_any_sound)
    show "\<And>s. nview NDriver s = view Driver (proj 0 s)" by (simp add: proj_def)
    show "\<And>c d. mc 0 c = Some d \<Longrightarrow> nflows (nactor c) NDriver \<longleftrightarrow> flows (actor d) Driver"
      subgoal for c d by (cases c; cases "case c of NDmaRead p \<Rightarrow> p | NDmaWrite p \<Rightarrow> p | _ \<Rightarrow> NDriverPage")
        (auto simp: nflows_def flows_def split: if_splits)
      done
  qed
qed

end
