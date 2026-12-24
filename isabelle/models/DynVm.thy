(* Dynamic VMs on seL4 at the level of its abstract specification (src/models/dynvm.rs):
   the conditions that replace the fixed policy of seL4's confidentiality theorem. Two owners
   X and Y, the node VM N and the control plane C; two pod slots that host different owners
   over time; six physical frames. Contents of any size: owners and N write any value except 3,
   which stands for what N wrote through the crypto component; the checker runs with the values
   0 to 3 (AnyValue.thy), and sep_any_sound and inv_any_sound hold for all. *)

theory DynVm
  imports AnyValue
begin

definition NSLOT :: nat where "NSLOT = 2"
definition NFRAME :: nat where "NFRAME = 6"
definition REGION :: nat where "REGION = 3"
definition SHARED :: nat where "SHARED = 5"

datatype area = ABase | AGrow | AVirtio
datatype cmd = Create nat nat | Destroy nat | Grow nat | Shrink nat | Write nat area nat
  | NWrite nat nat | Grab nat | NCopy nat nat
datatype party = X | Y | N | C
datatype view_t = VPod "(nat \<times> nat option \<times> nat \<times> bool) option" | VNode "nat option list" "(bool \<times> nat) option list"
  | VCtl "nat option list"

record state =
  frame_slot :: "nat list"   \<comment> \<open>0: free, k + 1: allocated to slot k\<close>
  content :: "nat list"
  owner :: "nat option list"
  base :: "nat option list"
  virtio :: "nat option list"
  grow :: "nat option list"
  map_grow :: "nat option list"
  n_map :: "nat option list"
  grow_fail :: "bool list"

record rules =
  zero_on_retype :: bool       \<comment> \<open>retype gives zeroed frames\<close>
  region_per_slot :: bool      \<comment> \<open>each slot has its own memory region\<close>
  revoke_on_shrink :: bool     \<comment> \<open>a returned frame is unmapped\<close>
  revoke_n_on_destroy :: bool  \<comment> \<open>N loses its mapping when a pod is destroyed\<close>
  n_gets_virtio_only :: bool   \<comment> \<open>N maps only the virtio page\<close>
  crypto :: bool               \<comment> \<open>the crypto component encrypts virtio messages\<close>
  pad :: bool                  \<comment> \<open>fixed-size messages on a fixed schedule\<close>
  interface_caps_only :: bool  \<comment> \<open>a pod holds no untyped memory\<close>

definition correct :: rules where
  "correct = \<lparr>zero_on_retype = True, region_per_slot = True, revoke_on_shrink = True, revoke_n_on_destroy = True,
     n_gets_virtio_only = True, crypto = True, pad = True, interface_caps_only = True\<rparr>"

definition pool :: "rules \<Rightarrow> nat \<Rightarrow> nat list" where
  "pool r k = (if region_per_slot r then [k * REGION..<(k + 1) * REGION] else [0..<SHARED])"

definition free :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> nat" where
  "free r s k = length (filter (\<lambda>f. frame_slot s ! f = 0) (pool r k))"

definition take_frame :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> state" where
  "take_frame r s k f = s\<lparr>frame_slot := (frame_slot s)[f := k + 1],
     content := (if zero_on_retype r then (content s)[f := 0] else content s)\<rparr>"

definition alloc :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> (state \<times> nat) option" where
  "alloc r s k = map_option (\<lambda>f. (take_frame r s k f, f)) (find (\<lambda>f. frame_slot s ! f = 0) (pool r k))"

text \<open>What N writes into a frame: through the crypto component, a virtio page gets garbage (3).\<close>
definition n_value :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "n_value r s f x = (if crypto r \<and> Some f \<in> set (virtio s) \<and> (x \<noteq> 0 \<or> pad r) then 3 else x)"

definition slot_of :: "state \<Rightarrow> nat \<Rightarrow> nat option" where
  "slot_of s o' = find (\<lambda>k. owner s ! k = Some o') [0..<NSLOT]"

definition area_frame :: "state \<Rightarrow> nat \<Rightarrow> area \<Rightarrow> nat option" where
  "area_frame s k a = (case a of ABase \<Rightarrow> base s ! k | AGrow \<Rightarrow> map_grow s ! k | AVirtio \<Rightarrow> virtio s ! k)"

fun step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s (Create k o') = (if owner s ! k \<noteq> None \<or> slot_of s o' \<noteq> None \<or> free r s k < 2 then None else
     (case alloc r s k of None \<Rightarrow> None | Some (s1, b) \<Rightarrow>
      (case alloc r s1 k of None \<Rightarrow> None | Some (s2, v) \<Rightarrow>
        Some (s2\<lparr>owner := (owner s2)[k := Some o'], base := (base s2)[k := Some b], virtio := (virtio s2)[k := Some v],
                 grow := (grow s2)[k := None], map_grow := (map_grow s2)[k := None], grow_fail := (grow_fail s2)[k := False],
                 n_map := (n_map s2)[k := Some (if n_gets_virtio_only r then v else b)]\<rparr>))))"
| "step r s (Destroy k) = (if owner s ! k = None then None else
     let fs = List.map_filter id [base s ! k, virtio s ! k, grow s ! k] in
     Some (s\<lparr>frame_slot := foldl (\<lambda>m f. m[f := 0]) (frame_slot s) fs,
             owner := (owner s)[k := None], base := (base s)[k := None], virtio := (virtio s)[k := None],
             grow := (grow s)[k := None], map_grow := (map_grow s)[k := None], grow_fail := (grow_fail s)[k := False],
             n_map := (if revoke_n_on_destroy r then (n_map s)[k := None] else n_map s)\<rparr>))"
| "step r s (Grow o') = (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow> if grow s ! k \<noteq> None then None else
     (case alloc r s k of
        Some (s1, f) \<Rightarrow> Some (s1\<lparr>grow := (grow s1)[k := Some f], map_grow := (map_grow s1)[k := Some f],
                                  grow_fail := (grow_fail s1)[k := False]\<rparr>)
      | None \<Rightarrow> Some (s\<lparr>grow_fail := (grow_fail s)[k := True]\<rparr>)))"
| "step r s (Grab o') = (if interface_caps_only r then None else
     (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow> if grow s ! k \<noteq> None then None else
      (case find (\<lambda>f. frame_slot s ! f = 0) [0..<NFRAME] of None \<Rightarrow> None | Some f \<Rightarrow>
        let s1 = take_frame r s k f in
        Some (s1\<lparr>grow := (grow s1)[k := Some f], map_grow := (map_grow s1)[k := Some f],
                 grow_fail := (grow_fail s1)[k := False]\<rparr>))))"
| "step r s (Shrink o') = (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow>
     (case grow s ! k of None \<Rightarrow> None | Some f \<Rightarrow>
       Some (s\<lparr>frame_slot := (frame_slot s)[f := 0], grow := (grow s)[k := None],
               map_grow := (if revoke_on_shrink r then (map_grow s)[k := None] else map_grow s)\<rparr>)))"
| "step r s (Write o' a x) = (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow>
     (case area_frame s k a of None \<Rightarrow> None | Some f \<Rightarrow> Some (s\<lparr>content := (content s)[f := x]\<rparr>)))"
| "step r s (NWrite k x) = (case n_map s ! k of None \<Rightarrow> None | Some f \<Rightarrow>
     Some (s\<lparr>content := (content s)[f := n_value r s f x]\<rparr>))"
| "step r s (NCopy a b) = (case (n_map s ! a, n_map s ! b) of (Some fr, Some t) \<Rightarrow>
     Some (s\<lparr>content := (content s)[t := n_value r s t (content s ! fr)]\<rparr>) | _ \<Rightarrow> None)"

definition cmds :: "rules \<Rightarrow> cmd list" where
  "cmds r = concat (map (\<lambda>k. [Create k 0, Create k 1, Destroy k, NWrite k 0, NWrite k 1, NWrite k 2, NCopy k (1 - k)]) [0..<NSLOT])
     @ concat (map (\<lambda>o'. [Grow o', Shrink o'] @ (if interface_caps_only r then [] else [Grab o'])
          @ concat (map (\<lambda>a. [Write o' a 0, Write o' a 1, Write o' a 2]) [ABase, AGrow, AVirtio])) [0, 1])"

definition init :: state where
  "init = \<lparr>frame_slot = replicate NFRAME 0, content = replicate NFRAME 0, owner = replicate NSLOT None,
     base = replicate NSLOT None, virtio = replicate NSLOT None, grow = replicate NSLOT None,
     map_grow = replicate NSLOT None, n_map = replicate NSLOT None, grow_fail = replicate NSLOT False\<rparr>"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (Create _ _) = C" | "actor (Destroy _) = C"
| "actor (Grow o') = (if o' = 0 then X else Y)" | "actor (Shrink o') = (if o' = 0 then X else Y)"
| "actor (Grab o') = (if o' = 0 then X else Y)" | "actor (Write o' _ _) = (if o' = 0 then X else Y)"
| "actor (NWrite _ _) = N" | "actor (NCopy _ _) = N"

text \<open>A pod sees the frames it maps and whether its last growth failed; N sees the frames it maps,
  of an encrypted virtio page only whether a message is there, (True, 0), and nothing more with
  padding; otherwise the content, (False, x). C sees which owner runs in which slot.\<close>
fun view :: "rules \<Rightarrow> party \<Rightarrow> state \<Rightarrow> view_t" where
  "view r N s = VNode (owner s) (map (map_option (\<lambda>f. let x = content s ! f; iv = Some f \<in> set (virtio s) in
       if crypto r \<and> iv \<and> (pad r \<or> x \<noteq> 0 \<and> x \<noteq> 3) then (True, 0) else (False, x))) (n_map s))"
| "view r C s = VCtl (owner s)"
| "view r p s = (let o' = (if p = X then 0 else 1); cont = (\<lambda>f. map_option (\<lambda>f. content s ! f) f) in
     VPod (map_option (\<lambda>k. (dflt 0 (cont (base s ! k)), cont (map_grow s ! k), dflt 0 (cont (virtio s ! k)), grow_fail s ! k))
             (slot_of s o')))"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where
  "flows a b \<longleftrightarrow> a = b \<or> a = C \<or> (a = N \<and> (b = X \<or> b = Y))"

text \<open>P2: every pod maps only frames of its own slot (and region), N maps only virtio pages of
  live pods, and no frame is mapped twice.\<close>
definition structure_ok :: "rules \<Rightarrow> state \<Rightarrow> bool" where
  "structure_ok r s \<longleftrightarrow> (\<forall>k \<in> set [0..<NSLOT].
       (\<forall>f \<in> set (List.map_filter id [base s ! k, virtio s ! k, map_grow s ! k]).
          frame_slot s ! f = k + 1 \<and> (region_per_slot r \<longrightarrow> f \<in> set (pool r k)))
     \<and> (n_map s ! k \<noteq> None \<longrightarrow> owner s ! k \<noteq> None \<and> n_map s ! k = virtio s ! k))
   \<and> distinct (concat (map (\<lambda>k. List.map_filter id [base s ! k, virtio s ! k, map_grow s ! k]) [0..<NSLOT]))"

text \<open>Secrecy: Y writes other values in the second run.\<close>
fun vary_y :: "cmd \<Rightarrow> cmd" where
  "vary_y (Write o' a v) = (if o' = 1 then Write o' a (if v = 1 then 2 else if v = 2 then 1 else v) else Write o' a v)"
| "vary_y c = c"

section \<open>Keys (not trusted)\<close>

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack (frame_slot s @ content s @ map (dopt id) (owner s) @ map (dopt id) (base s) @ map (dopt id) (virtio s)
     @ map (dopt id) (grow s) @ map (dopt id) (map_grow s) @ map (dopt id) (n_map s) @ map dbool (grow_fail s))"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 26 k; at = dnth d; ns = (\<lambda>i m. map (\<lambda>j. at (i + j)) [0..<m]);
     os = (\<lambda>i. map (\<lambda>j. gopt id (at (i + j))) [0..<2]) in
     \<lparr>frame_slot = ns 0 6, content = ns 6 6, owner = os 12, base = os 14, virtio = os 16, grow = os 18,
      map_grow = os 20, n_map = os 22, grow_fail = map (\<lambda>j. gbool (at (24 + j))) [0..<2]\<rparr>)"

section \<open>Checks\<close>

text \<open>What the step needs of a state, whatever its contents; the checker tests it in every state.\<close>
definition wf :: "state \<Rightarrow> bool" where
  "wf s \<longleftrightarrow> length (content s) = NFRAME \<and> length (base s) = NSLOT \<and> length (virtio s) = NSLOT
     \<and> length (map_grow s) = NSLOT \<and> length (n_map s) = NSLOT
     \<and> list_all (pred_option (\<lambda>f. f < NFRAME)) (base s @ virtio s @ map_grow s @ n_map s)"

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init (cmds r) (step r) dec enc (\<lambda>s. structure_ok r s \<and> wf s)"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init (cmds r) (step r) \<Longrightarrow> structure_ok r s"
proof -
  assume n: "0 < n" and chk: "\<forall>i < n. inv r n i ks" and s: "s \<in> reach init (cmds r) (step r)"
  have "structure_ok r s \<and> wf s" by (rule inv_check_sound[OF n chk[unfolded inv_def] s])
  then show ?thesis by simp
qed

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sepw_check init (cmds r) (step r) flows actor (view r) wf dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sepw_check_sound)

definition sec :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sec r = sec_check init (cmds r) (step r) vary_y (view r) [X, N, C] dec enc"

theorem sec_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec r n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow> u \<in> {X, N, C} \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (map vary_y cs))"
  unfolding sec_def by (drule sec_check_sound) auto


section \<open>Values of any size\<close>

definition K :: "nat set" where "K = {0, 3}"

interpretation lab: labels K 1 2 by standard (auto simp: K_def)

definition ren :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "ren a = cls K 1 2 a"

lemma ren_0 [simp]: "ren a 0 = 0" and ren_3 [simp]: "ren a 3 = 3"
  and ren_eq0 [simp]: "ren a x = 0 \<longleftrightarrow> x = 0" and ren_eq3 [simp]: "ren a x = 3 \<longleftrightarrow> x = 3"
  and ren_not3: "x \<noteq> 3 \<Longrightarrow> ren a x \<in> {0, 1, 2}"
  by (auto simp: ren_def cls_def K_def)

lemma ren_gt0 [simp]: "0 < ren a x \<longleftrightarrow> 0 < x"
  by (auto simp: ren_def cls_def K_def)

lemma ren_sep: "(\<forall>a. ren a x = ren a y) \<Longrightarrow> x = y"
  unfolding ren_def by (rule lab.h_sep)

definition rs :: "nat \<Rightarrow> state \<Rightarrow> state" where "rs a s = s\<lparr>content := map (ren a) (content s)\<rparr>"

fun rc :: "nat \<Rightarrow> cmd \<Rightarrow> cmd" where
  "rc a (Write o' ar x) = Write o' ar (ren a x)"
| "rc a (NWrite k x) = NWrite k (ren a x)"
| "rc a c = c"

text \<open>The commands of the real model: those of the checker, with any value but 3 written.\<close>
definition real :: "rules \<Rightarrow> cmd \<Rightarrow> bool" where
  "real r c \<longleftrightarrow> c \<in> set (cmds r) \<or> (\<exists>o' ar x. c = Write o' ar x \<and> o' < 2 \<and> x \<noteq> 3)
     \<or> (\<exists>k x. c = NWrite k x \<and> k < NSLOT \<and> x \<noteq> 3)"

lemma rs_simps [simp]: "content (rs a s) = map (ren a) (content s)" "frame_slot (rs a s) = frame_slot s"
  "owner (rs a s) = owner s" "base (rs a s) = base s" "virtio (rs a s) = virtio s" "grow (rs a s) = grow s"
  "map_grow (rs a s) = map_grow s" "n_map (rs a s) = n_map s" "grow_fail (rs a s) = grow_fail s"
  by (simp_all add: rs_def)

lemma rs_upd [simp]: "rs a (s\<lparr>frame_slot := x1\<rparr>) = (rs a s)\<lparr>frame_slot := x1\<rparr>"
  "rs a (s\<lparr>owner := x2\<rparr>) = (rs a s)\<lparr>owner := x2\<rparr>" "rs a (s\<lparr>base := x3\<rparr>) = (rs a s)\<lparr>base := x3\<rparr>"
  "rs a (s\<lparr>virtio := x4\<rparr>) = (rs a s)\<lparr>virtio := x4\<rparr>" "rs a (s\<lparr>grow := x5\<rparr>) = (rs a s)\<lparr>grow := x5\<rparr>"
  "rs a (s\<lparr>map_grow := x6\<rparr>) = (rs a s)\<lparr>map_grow := x6\<rparr>" "rs a (s\<lparr>n_map := x7\<rparr>) = (rs a s)\<lparr>n_map := x7\<rparr>"
  "rs a (s\<lparr>grow_fail := x8\<rparr>) = (rs a s)\<lparr>grow_fail := x8\<rparr>"
  "rs a (s\<lparr>content := y\<rparr>) = s\<lparr>content := map (ren a) y\<rparr>" "(rs a s)\<lparr>content := y\<rparr> = s\<lparr>content := y\<rparr>"
  by (simp_all add: rs_def)

lemma wf_rs [simp]: "wf (rs a s) = wf s"
  by (simp add: wf_def)

lemma structure_rs [simp]: "structure_ok r (rs a s) = structure_ok r s"
  by (simp add: structure_ok_def)

lemma free_rs [simp]: "free r (rs a s) k = free r s k"
  by (simp add: free_def)

lemma take_rs [simp]: "take_frame r (rs a s) k f = rs a (take_frame r s k f)"
  by (simp add: take_frame_def map_update)

lemma alloc_rs: "alloc r (rs a s) k = map_option (\<lambda>(t, f). (rs a t, f)) (alloc r s k)"
  by (simp add: alloc_def option.map_comp comp_def)

lemma slot_rs [simp]: "slot_of (rs a s) o' = slot_of s o'"
  by (simp add: slot_of_def)

lemma area_rs [simp]: "area_frame (rs a s) k ar = area_frame s k ar"
  by (cases ar) (simp_all add: area_frame_def)

lemma n_value_rs [simp]: "n_value r (rs a s) f (ren a x) = ren a (n_value r s f x)"
  by (simp add: n_value_def)


lemma wf_all: "wf s \<Longrightarrow> x \<in> set (base s) \<union> set (virtio s) \<union> set (map_grow s) \<union> set (n_map s) \<Longrightarrow>
    pred_option (\<lambda>f. f < length (content s)) x"
  by (auto simp: wf_def list_all_iff)

lemma wf_nth: assumes "wf s" "k < NSLOT"
  shows "pred_option (\<lambda>f. f < length (content s)) (base s ! k)" "pred_option (\<lambda>f. f < length (content s)) (virtio s ! k)"
    "pred_option (\<lambda>f. f < length (content s)) (map_grow s ! k)" "pred_option (\<lambda>f. f < length (content s)) (n_map s ! k)"
proof -
  have l: "k < length (base s)" "k < length (virtio s)" "k < length (map_grow s)" "k < length (n_map s)"
    using assms by (simp_all add: wf_def)
  show "pred_option (\<lambda>f. f < length (content s)) (base s ! k)" using wf_all[OF assms(1)] nth_mem[OF l(1)] by blast
  show "pred_option (\<lambda>f. f < length (content s)) (virtio s ! k)" using wf_all[OF assms(1)] nth_mem[OF l(2)] by blast
  show "pred_option (\<lambda>f. f < length (content s)) (map_grow s ! k)" using wf_all[OF assms(1)] nth_mem[OF l(3)] by blast
  show "pred_option (\<lambda>f. f < length (content s)) (n_map s ! k)" using wf_all[OF assms(1)] nth_mem[OF l(4)] by blast
qed

lemma wf_nmap: "wf s \<Longrightarrow> k < NSLOT \<Longrightarrow> n_map s ! k = Some f \<Longrightarrow> f < length (content s)"
  using wf_nth(4)[of s k] by simp

lemma edge:
  assumes w: "wf s" and c: "real r c"
  shows "step r (rs a s) (rc a c) = map_option (rs a) (step r s c)"
proof (cases c)
  case (Create k o')
  show ?thesis
  proof (cases "alloc r s k")
    case None then show ?thesis using Create by (simp add: alloc_rs)
  next
    case (Some p)
    obtain s1 b where p: "p = (s1, b)" by (cases p)
    note a1 = Some
    show ?thesis
    proof (cases "alloc r s1 k")
      case None then show ?thesis using Create a1 p by (simp add: alloc_rs)
    next
      case (Some q)
      obtain s2 v where q: "q = (s2, v)" by (cases q)
      show ?thesis using Create a1 p Some q by (simp add: alloc_rs)
    qed
  qed
next
  case (Destroy k) then show ?thesis by (simp add: Let_def)
next
  case (Grow o') then show ?thesis
    by (auto simp: alloc_rs split: option.splits)
next
  case (Grab o') then show ?thesis
    by (auto simp: Let_def split: option.splits)
next
  case (Shrink o') then show ?thesis by (auto split: option.splits)
next
  case (Write o' ar x) then show ?thesis by (auto simp: map_update split: option.splits)
next
  case (NWrite k x)
  then show ?thesis by (auto simp: map_update split: option.splits)
next
  case (NCopy k1 k2)
  have k: "k1 < NSLOT" "k2 < NSLOT" using c NCopy by (auto simp: real_def cmds_def NSLOT_def split: if_splits)
  show ?thesis
  proof (cases "n_map s ! k1")
    case None then show ?thesis using NCopy by simp
  next
    case (Some fr)
    have "fr < length (content s)" by (rule wf_nmap[OF w k(1) Some])
    then show ?thesis using NCopy Some
      by (cases "n_map s ! k2") (simp_all add: map_update)
  qed
qed

lemma rc_cover: "real r c \<Longrightarrow> rc a c \<in> set (cmds r)"
proof -
  assume c: "real r c"
  show ?thesis
  proof (cases c)
    case (Write o' ar x)
    then have "o' < 2" "x \<noteq> 3" using c by (auto simp: real_def cmds_def split: if_splits)
    then show ?thesis using Write ren_not3[of x a] by (cases ar) (auto simp: cmds_def)
  next
    case (NWrite k x)
    then have "k < 2" "x \<noteq> 3" using c by (auto simp: real_def cmds_def NSLOT_def split: if_splits)
    then show ?thesis using NWrite ren_not3[of x a] by (auto simp: cmds_def NSLOT_def)
  qed (use c in \<open>auto simp: real_def\<close>)
qed

lemma actor_rc [simp]: "actor (rc a c) = actor c"
  by (cases c) simp_all

text \<open>The views with renamed contents.\<close>
fun rview :: "(nat \<Rightarrow> nat) \<Rightarrow> view_t \<Rightarrow> view_t" where
  "rview f (VPod p) = VPod (map_option (\<lambda>(b, g, v, fl). (f b, map_option f g, f v, fl)) p)"
| "rview f (VNode os xs) = VNode os (map (map_option (\<lambda>(m, x). (m, f x))) xs)"
| "rview f (VCtl os) = VCtl os"

lemma slot_lt: "slot_of s o' = Some k \<Longrightarrow> k < NSLOT"
  by (auto simp: slot_of_def dest: find_Some_iff[THEN iffD1])

lemma cont_rs: "pred_option (\<lambda>f. f < length (content s)) p \<Longrightarrow>
    map_option (\<lambda>f. map (ren a) (content s) ! f) p = map_option (ren a) (map_option (\<lambda>f. content s ! f) p)"
  by (cases p) auto

lemma cont_k: assumes "wf s" "k < NSLOT"
  shows "map_option (\<lambda>f. map (ren a) (content s) ! f) (base s ! k) = map_option (ren a) (map_option (\<lambda>f. content s ! f) (base s ! k))"
    "map_option (\<lambda>f. map (ren a) (content s) ! f) (virtio s ! k) = map_option (ren a) (map_option (\<lambda>f. content s ! f) (virtio s ! k))"
    "map_option (\<lambda>f. map (ren a) (content s) ! f) (map_grow s ! k) = map_option (ren a) (map_option (\<lambda>f. content s ! f) (map_grow s ! k))"
  by (rule cont_rs, rule wf_nth[OF assms])+

lemma dflt_ren: "dflt 0 (map_option (ren a) p) = ren a (dflt 0 p)"
  by (cases p) (simp_all add: dflt_def)

lemma view_rs:
  assumes w: "wf s"
  shows "view r u (rs a s) = rview (ren a) (view r u s)"
proof (cases u)
  case N
  have "f < length (content s)" if "x \<in> set (n_map s)" "f \<in> set_option x" for x f
    using wf_all[OF w, of x] that by (auto simp: option.pred_set)
  then show ?thesis using N by (auto simp: Let_def option.map_comp intro!: option.map_cong0)
next
  case C then show ?thesis by simp
next
  case X
  show ?thesis
  proof (cases "slot_of s 0")
    case (Some k)
    then have "k < NSLOT" by (rule slot_lt)
    then show ?thesis using X Some by (simp add: Let_def cont_k[OF w] dflt_ren del: option.map_comp)
  qed (use X in \<open>simp add: Let_def\<close>)
next
  case Y
  show ?thesis
  proof (cases "slot_of s 1")
    case (Some k)
    then have "k < NSLOT" by (rule slot_lt)
    then show ?thesis using Y Some by (simp add: Let_def cont_k[OF w] dflt_ren del: option.map_comp)
  qed (use Y in \<open>simp add: Let_def\<close>)
qed

lemma ren_sep_opt: "(\<forall>a. map_option (ren a) p = map_option (ren a) q) \<Longrightarrow> p = q"
  by (erule sep_opt) (erule ren_sep)

lemma rview_sep: "(\<forall>a. rview (ren a) v = rview (ren a) w) \<Longrightarrow> v = w"
proof (cases v; cases w)
  fix p q assume all: "\<forall>a. rview (ren a) v = rview (ren a) w" and v: "v = VPod p" and w: "w = VPod q"
  have "\<forall>a. map_option (\<lambda>(b, g, x, fl). (ren a b, map_option (ren a) g, ren a x, fl)) p
           = map_option (\<lambda>(b, g, x, fl). (ren a b, map_option (ren a) g, ren a x, fl)) q"
    using all v w by simp
  then have "p = q"
  proof (rule sep_opt[where f = "\<lambda>a (b, g, x, fl). (ren a b, map_option (ren a) g, ren a x, fl)"])
    fix y z :: "nat \<times> nat option \<times> nat \<times> bool"
    assume e: "\<forall>a. (case y of (b, g, x, fl) \<Rightarrow> (ren a b, map_option (ren a) g, ren a x, fl))
                  = (case z of (b, g, x, fl) \<Rightarrow> (ren a b, map_option (ren a) g, ren a x, fl))"
    obtain b g x fl where y: "y = (b, g, x, fl)" by (cases y) blast
    obtain b' g' x' fl' where z: "z = (b', g', x', fl')" by (cases z) blast
    have "b = b'" by (rule ren_sep) (use e y z in simp)
    moreover have "g = g'" by (rule ren_sep_opt) (use e y z in simp)
    moreover have "x = x'" by (rule ren_sep) (use e y z in simp)
    moreover have "fl = fl'" using e y z by simp
    ultimately show "y = z" using y z by simp
  qed
  then show "v = w" using v w by simp
next
  fix os xs os' xs' assume all: "\<forall>a. rview (ren a) v = rview (ren a) w" and v: "v = VNode os xs" and w: "w = VNode os' xs'"
  have "\<forall>a. map (map_option (\<lambda>(m, x). (m, ren a x))) xs = map (map_option (\<lambda>(m, x). (m, ren a x))) xs'"
    using all v w by simp
  then have "xs = xs'"
  proof (rule sep_list[where f = "\<lambda>a. map_option (\<lambda>(m, x). (m, ren a x))"])
    fix p q :: "(bool \<times> nat) option"
    assume "\<forall>a. map_option (\<lambda>(m, x). (m, ren a x)) p = map_option (\<lambda>(m, x). (m, ren a x)) q"
    then show "p = q"
    proof (rule sep_opt[where f = "\<lambda>a (m, x). (m, ren a x)"])
      fix y z :: "bool \<times> nat"
      assume e: "\<forall>a. (case y of (m, x) \<Rightarrow> (m, ren a x)) = (case z of (m, x) \<Rightarrow> (m, ren a x))"
      obtain m x where y: "y = (m, x)" by (cases y)
      obtain m' x' where z: "z = (m', x')" by (cases z)
      have "x = x'" by (rule ren_sep) (use e y z in simp)
      then show "y = z" using e y z by simp
    qed
  qed
  moreover have "os = os'" using all v w by simp
  ultimately show "v = w" using v w by simp
qed (auto)

text \<open>For any contents the owners and N write (other than 3), in any order.\<close>
theorem sep_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> \<forall>c \<in> set cs. real r c \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def
proof (rule sep_any[where rs = rs and rc = rc and real = "real r"])
  show "\<And>a. rs a init = init" by (simp add: init_def rs_def)
  show "\<And>a c. real r c \<Longrightarrow> rc a c \<in> set (cmds r)" by (rule rc_cover)
  show "\<And>a s c. wf s \<Longrightarrow> real r c \<Longrightarrow> step r (rs a s) (rc a c) = map_option (rs a) (step r s c)" by (rule edge)
  show "\<And>s t. wf s \<Longrightarrow> wf t \<Longrightarrow> (\<forall>a. view r u (rs a s) = view r u (rs a t)) \<Longrightarrow> view r u s = view r u t"
    using view_rs rview_sep by metis
qed auto

theorem inv_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> \<forall>c \<in> set cs. real r c \<Longrightarrow> s \<in> reach init cs (step r) \<Longrightarrow> structure_ok r s"
  unfolding inv_def
proof (rule inv_any[where rs = "rs 0" and rc = "rc 0" and real = "real r" and wfs = wf])
  show "rs 0 init = init" by (simp add: init_def rs_def)
  show "\<And>c. real r c \<Longrightarrow> rc 0 c \<in> set (cmds r)" by (rule rc_cover)
  show "\<And>s c. wf s \<Longrightarrow> real r c \<Longrightarrow> step r (rs 0 s) (rc 0 c) = map_option (rs 0) (step r s c)" by (rule edge)
qed simp_all

end
