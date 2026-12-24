(* One slot of the VMs-at-runtime model with a node VM per security group, seen from a group G
   (src/models/dynvm_slot.rs, group mode; src/models/dynvm.rs, DynVm::per_group). The owner is
   seen as none (0), an owner of G (1) or an owner of another group (2); the slot's N mapping
   belongs to the N of the owner's group. The crypto component does not pad. N of G copies only
   from slots of G, whose content is the same in both runs (GInj x x); another group's N acts
   only on its own group's slots, and the purged run drops it. DynVmGroupMany.thy proves that
   every slot of the model with any number of slots, owners and groups stays in the states the
   checker accepted here. *)

theory DynVmGroupSlot
  imports DynVmSlot
begin

datatype gcmd = GCreate bool bool | GDestroy | GGrow bool | GShrink bool | GWrite bool area nat
  | GNWrite bool nat | GSelf bool | GInj bool nat nat

text \<open>Without padding an empty virtio page stays empty.\<close>
definition gnval :: "ls \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gnval l f x = (if lvio l = Some f \<and> x \<noteq> 0 then 3 else x)"

definition gput :: "bool \<Rightarrow> ls \<Rightarrow> nat \<Rightarrow> ls option" where
  "gput me l x = (if \<not> lmatch me l then None else (case lnmp l of None \<Rightarrow> None | Some f \<Rightarrow>
     Some (l\<lparr>lcont := (lcont l)[f := gnval l f x]\<rparr>)))"

fun gstep1 :: "nat \<Rightarrow> ls \<Rightarrow> gcmd \<Rightarrow> ls option" where
  "gstep1 r l (GCreate me e) = lstep1 r l (LCreate me e)"
| "gstep1 r l GDestroy = lstep1 r l LDestroy"
| "gstep1 r l (GGrow me) = lstep1 r l (LGrow me)"
| "gstep1 r l (GShrink me) = lstep1 r l (LShrink me)"
| "gstep1 r l (GWrite me a x) = lstep1 r l (LWrite me a x)"
| "gstep1 r l (GNWrite me x) = gput me l x"
| "gstep1 r l (GSelf me) = (case lnmp l of None \<Rightarrow> None | Some f \<Rightarrow> gput me l (lcont l ! f))"
| "gstep1 r l (GInj me x1 x2) = gput me l (if r = 1 then x1 else x2)"

text \<open>Which commands the purged run keeps, for the observer: 0 the group G, 2 C.\<close>
fun gkept :: "nat \<Rightarrow> gcmd \<Rightarrow> bool" where
  "gkept obs (GCreate _ _) = True"
| "gkept obs GDestroy = True"
| "gkept obs (GGrow me) = (obs = 0 \<and> me)"
| "gkept obs (GShrink me) = (obs = 0 \<and> me)"
| "gkept obs (GWrite me _ _) = (obs = 0 \<and> me)"
| "gkept obs (GNWrite me _) = (obs = 0 \<and> me)"
| "gkept obs (GSelf me) = (obs = 0 \<and> me)"
| "gkept obs (GInj me _ _) = (obs = 0 \<and> me)"

definition gpstep :: "nat \<Rightarrow> lp \<Rightarrow> gcmd \<Rightarrow> lp option" where
  "gpstep obs p c = (let r1 = gstep1 1 (l1 p) c; r2 = (if gkept obs c then gstep1 2 (l2 p) c else None);
     e = (case c of
            GCreate _ eqb \<Rightarrow> (if r1 \<noteq> None \<and> r2 \<noteq> None then True else if r1 = None \<and> r2 = None then leq p else eqb)
          | GDestroy \<Rightarrow> (if r1 = None \<and> r2 = None then leq p else True)
          | _ \<Rightarrow> leq p) in
     Some \<lparr>l1 = dflt (l1 p) r1, l2 = dflt (l2 p) r2, leq = e\<rparr>)"

definition gcmds :: "nat \<Rightarrow> gcmd list" where
  "gcmds obs = (let mes = (if obs = 0 then [True, False] else [False]) in
     concat (map (\<lambda>me. [GCreate me True, GCreate me False, GGrow me, GShrink me]
        @ concat (map (\<lambda>a. map (GWrite me a) [0, 1, 2]) [ABase, AGrow, AVirtio])) mes)
     @ [GDestroy]
     @ concat (map (\<lambda>me. [GNWrite me 0, GNWrite me 1, GNWrite me 2, GSelf me]
        @ map (\<lambda>x. GInj me x x) [0, 1, 2, 3]) mes))"

text \<open>What N of G sees of a virtio page without padding: whether a message of a pod is there.\<close>
definition gnview :: "ls \<Rightarrow> (bool \<times> nat) option" where
  "gnview l = map_option (\<lambda>f. let x = lcont l ! f in
     if lvio l = Some f \<and> (x = 1 \<or> x = 2) then (True, 0) else (False, x)) (lnmp l)"

definition ggood :: "nat \<Rightarrow> lp \<Rightarrow> bool" where
  "ggood obs p \<longleftrightarrow> wfl (l1 p) \<and> wfl (l2 p) \<and> lstruct (l1 p) \<and> lstruct (l2 p) \<and> leq p
     \<and> lown (l1 p) = lown (l2 p) \<and> (lnmp (l1 p) = None \<longleftrightarrow> lnmp (l2 p) = None)
     \<and> (obs = 0 \<longrightarrow> lown (l1 p) = 1 \<longrightarrow> lpodview (l1 p) = lpodview (l2 p) \<and> gnview (l1 p) = gnview (l2 p))"

definition ginv :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "ginv obs = inv_check linit (gcmds obs) (gpstep obs) ldec lenc (ggood obs)"

theorem ginv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. ginv obs n i ks \<Longrightarrow> p \<in> reach linit (gcmds obs) (gpstep obs) \<Longrightarrow> ggood obs p"
  unfolding ginv_def by (rule inv_check_sound)

end
