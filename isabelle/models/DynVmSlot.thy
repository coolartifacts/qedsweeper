(* One slot of the VMs-at-runtime model with the other slots as its environment
   (src/models/dynvm_slot.rs). A state is one slot in two runs (the run with all commands and
   the purged run), and whether the slot has the same owner in both. The owner is seen only as
   none, the observing owner (Me) or another owner; frames are numbered within the slot's
   region. The environment acts through N: it copies a message from another slot, whose
   content in each run is any value the checker allows (LInj). DynVmMany.thy proves that every
   slot of the model with any number of slots and owners stays in the states the checker
   accepted here. *)

theory DynVmSlot
  imports DynVm
begin

record ls =
  lown :: nat              \<comment> \<open>0 none, 1 Me, 2 another owner\<close>
  lfs :: "nat list"        \<comment> \<open>for each frame of the region: 0 free, 1 allocated to this slot\<close>
  lcont :: "nat list"
  lbas :: "nat option"
  lvio :: "nat option"
  lgrw :: "nat option"
  lmgr :: "nat option"
  lnmp :: "nat option"
  lgf :: bool

record lp =
  l1 :: ls
  l2 :: ls
  leq :: bool              \<comment> \<open>the same owner in both runs\<close>

datatype lcmd = LCreate bool bool | LDestroy | LGrow bool | LShrink bool | LWrite bool area nat
  | LNWrite nat | LSelf | LInj nat nat

definition lempty :: ls where
  "lempty = \<lparr>lown = 0, lfs = [0, 0, 0], lcont = [0, 0, 0], lbas = None, lvio = None, lgrw = None,
     lmgr = None, lnmp = None, lgf = False\<rparr>"

definition linit :: lp where "linit = \<lparr>l1 = lempty, l2 = lempty, leq = True\<rparr>"

definition lfree :: "ls \<Rightarrow> nat" where
  "lfree l = length (filter (\<lambda>i. lfs l ! i = 0) [0, 1, 2])"

definition lalloc :: "ls \<Rightarrow> (ls \<times> nat) option" where
  "lalloc l = map_option (\<lambda>i. (l\<lparr>lfs := (lfs l)[i := 1], lcont := (lcont l)[i := 0]\<rparr>, i))
     (find (\<lambda>i. lfs l ! i = 0) [0, 1, 2])"

definition lnval :: "ls \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "lnval l f x = (if lvio l = Some f then 3 else x)"

definition lmatch :: "bool \<Rightarrow> ls \<Rightarrow> bool" where
  "lmatch me l \<longleftrightarrow> lown l = (if me then 1 else 2)"

definition larea :: "ls \<Rightarrow> area \<Rightarrow> nat option" where
  "larea l a = (case a of ABase \<Rightarrow> lbas l | AGrow \<Rightarrow> lmgr l | AVirtio \<Rightarrow> lvio l)"

text \<open>One run (r = 1 or 2); LInj x1 x2 brings x1 in the first run and x2 in the second.\<close>
fun lstep1 :: "nat \<Rightarrow> ls \<Rightarrow> lcmd \<Rightarrow> ls option" where
  "lstep1 r l (LCreate me _) = (if lown l \<noteq> 0 \<or> lfree l < 2 then None else
     (case lalloc l of None \<Rightarrow> None | Some (la, b) \<Rightarrow>
      (case lalloc la of None \<Rightarrow> None | Some (lb, v) \<Rightarrow>
        Some (lb\<lparr>lown := (if me then 1 else 2), lbas := Some b, lvio := Some v, lgrw := None,
                 lmgr := None, lgf := False, lnmp := Some v\<rparr>))))"
| "lstep1 r l LDestroy = (if lown l = 0 then None else
     Some (l\<lparr>lfs := foldl (\<lambda>m f. m[f := 0]) (lfs l) (List.map_filter id [lbas l, lvio l, lgrw l]),
             lown := 0, lbas := None, lvio := None, lgrw := None, lmgr := None, lgf := False, lnmp := None\<rparr>))"
| "lstep1 r l (LGrow me) = (if \<not> lmatch me l \<or> lgrw l \<noteq> None then None else
     (case lalloc l of
        Some (la, f) \<Rightarrow> Some (la\<lparr>lgrw := Some f, lmgr := Some f, lgf := False\<rparr>)
      | None \<Rightarrow> Some (l\<lparr>lgf := True\<rparr>)))"
| "lstep1 r l (LShrink me) = (if \<not> lmatch me l then None else
     (case lgrw l of None \<Rightarrow> None | Some f \<Rightarrow>
       Some (l\<lparr>lfs := (lfs l)[f := 0], lgrw := None, lmgr := None\<rparr>)))"
| "lstep1 r l (LWrite me a x) = (if \<not> lmatch me l then None else
     (case larea l a of None \<Rightarrow> None | Some f \<Rightarrow> Some (l\<lparr>lcont := (lcont l)[f := x]\<rparr>)))"
| "lstep1 r l (LNWrite x) = (case lnmp l of None \<Rightarrow> None | Some f \<Rightarrow>
     Some (l\<lparr>lcont := (lcont l)[f := lnval l f x]\<rparr>))"
| "lstep1 r l LSelf = (case lnmp l of None \<Rightarrow> None | Some f \<Rightarrow>
     Some (l\<lparr>lcont := (lcont l)[f := lnval l f (lcont l ! f)]\<rparr>))"
| "lstep1 r l (LInj x1 x2) = (case lnmp l of None \<Rightarrow> None | Some f \<Rightarrow>
     Some (l\<lparr>lcont := (lcont l)[f := lnval l f (if r = 1 then x1 else x2)]\<rparr>))"

text \<open>Which commands the purged run keeps, for the observer: 0 an owner (Me), 1 N, 2 C.\<close>
fun lkept :: "nat \<Rightarrow> lcmd \<Rightarrow> bool" where
  "lkept obs (LCreate _ _) = True"
| "lkept obs LDestroy = True"
| "lkept obs (LGrow me) = (obs = 0 \<and> me)"
| "lkept obs (LShrink me) = (obs = 0 \<and> me)"
| "lkept obs (LWrite me _ _) = (obs = 0 \<and> me)"
| "lkept obs _ = (obs \<noteq> 2)"

definition lpstep :: "nat \<Rightarrow> lp \<Rightarrow> lcmd \<Rightarrow> lp option" where
  "lpstep obs p c = (let r1 = lstep1 1 (l1 p) c; r2 = (if lkept obs c then lstep1 2 (l2 p) c else None);
     e = (case c of
            LCreate _ eqb \<Rightarrow> (if r1 \<noteq> None \<and> r2 \<noteq> None then True else if r1 = None \<and> r2 = None then leq p else eqb)
          | LDestroy \<Rightarrow> (if r1 = None \<and> r2 = None then leq p else True)
          | _ \<Rightarrow> leq p) in
     Some \<lparr>l1 = dflt (l1 p) r1, l2 = dflt (l2 p) r2, leq = e\<rparr>)"

definition lcmds :: "nat \<Rightarrow> lcmd list" where
  "lcmds obs = (let mes = (if obs = 0 then [True, False] else [False]) in
     concat (map (\<lambda>me. [LCreate me True, LCreate me False, LGrow me, LShrink me]
        @ concat (map (\<lambda>a. map (LWrite me a) [0, 1, 2]) [ABase, AGrow, AVirtio])) mes)
     @ [LDestroy, LNWrite 0, LNWrite 1, LNWrite 2, LSelf]
     @ concat (map (\<lambda>x. map (LInj x) [0, 1, 2, 3]) [0, 1, 2, 3]))"

section \<open>What the checker tests in every state\<close>

definition wfl :: "ls \<Rightarrow> bool" where
  "wfl l \<longleftrightarrow> lown l \<le> 2 \<and> length (lfs l) = 3 \<and> length (lcont l) = 3 \<and> list_all (\<lambda>v. v \<le> 1) (lfs l)
     \<and> list_all (\<lambda>v. v \<le> 3) (lcont l) \<and> list_all (pred_option (\<lambda>i. i < 3)) [lbas l, lvio l, lgrw l, lmgr l, lnmp l]"

definition lmapped :: "ls \<Rightarrow> nat list" where
  "lmapped l = List.map_filter id [lbas l, lvio l, lmgr l]"

text \<open>P2 within the slot: what the pod maps is allocated to it and mapped once; N maps only the
  virtio page of a live pod.\<close>
definition lstruct :: "ls \<Rightarrow> bool" where
  "lstruct l \<longleftrightarrow> (\<forall>f \<in> set (lmapped l). lfs l ! f = 1) \<and> distinct (lmapped l)
     \<and> (lnmp l \<noteq> None \<longrightarrow> lown l \<noteq> 0 \<and> lnmp l = lvio l)"

definition lpodview :: "ls \<Rightarrow> nat \<times> nat option \<times> nat \<times> bool" where
  "lpodview l = (let cont = map_option (\<lambda>f. lcont l ! f) in
     (dflt 0 (cont (lbas l)), cont (lmgr l), dflt 0 (cont (lvio l)), lgf l))"

definition lnview :: "ls \<Rightarrow> (bool \<times> nat) option" where
  "lnview l = map_option (\<lambda>f. if lvio l = Some f then (True, 0) else (False, lcont l ! f)) (lnmp l)"

definition lgood :: "nat \<Rightarrow> lp \<Rightarrow> bool" where
  "lgood obs p \<longleftrightarrow> wfl (l1 p) \<and> wfl (l2 p) \<and> lstruct (l1 p) \<and> lstruct (l2 p) \<and> leq p
     \<and> lown (l1 p) = lown (l2 p) \<and> (lnmp (l1 p) = None \<longleftrightarrow> lnmp (l2 p) = None)
     \<and> (obs = 0 \<longrightarrow> lown (l1 p) = 1 \<longrightarrow> lpodview (l1 p) = lpodview (l2 p))
     \<and> (obs = 1 \<longrightarrow> lnview (l1 p) = lnview (l2 p))"

section \<open>Keys (not trusted)\<close>

definition lsdig :: "ls \<Rightarrow> nat list" where
  "lsdig l = [lown l] @ lfs l @ lcont l @ map (dopt id) [lbas l, lvio l, lgrw l, lmgr l, lnmp l] @ [dbool (lgf l)]"

definition lsund :: "nat list \<Rightarrow> ls" where
  "lsund d = (let at = dnth d in \<lparr>lown = at 0, lfs = [at 1, at 2, at 3], lcont = [at 4, at 5, at 6],
     lbas = gopt id (at 7), lvio = gopt id (at 8), lgrw = gopt id (at 9), lmgr = gopt id (at 10),
     lnmp = gopt id (at 11), lgf = gbool (at 12)\<rparr>)"

definition lenc :: "lp \<Rightarrow> integer" where
  "lenc p = pack (lsdig (l1 p) @ lsdig (l2 p) @ [dbool (leq p)])"

definition ldec :: "integer \<Rightarrow> lp" where
  "ldec k = (let d = unpack 27 k in
     \<lparr>l1 = lsund (take 13 d), l2 = lsund (take 13 (drop 13 d)), leq = gbool (dnth d 26)\<rparr>)"

definition linv :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "linv obs = inv_check linit (lcmds obs) (lpstep obs) ldec lenc (lgood obs)"

theorem linv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. linv obs n i ks \<Longrightarrow> p \<in> reach linit (lcmds obs) (lpstep obs) \<Longrightarrow> lgood obs p"
  unfolding linv_def by (rule inv_check_sound)

end
