(* Dynamic VMs on seL4 at the level of its abstract specification (src/models/dynvm.rs):
   the conditions that replace the fixed policy of seL4's confidentiality theorem. Two owners
   X and Y, the node VM N and the control plane C; two pod slots that host different owners
   over time; six physical frames. *)

theory DynVm
  imports Sweep
begin

definition NSLOT :: nat where "NSLOT = 2"
definition NFRAME :: nat where "NFRAME = 6"
definition REGION :: nat where "REGION = 3"
definition SHARED :: nat where "SHARED = 5"

datatype area = ABase | AGrow | AVirtio
datatype cmd = Create nat nat | Destroy nat | Grow nat | Shrink nat | Write nat area nat
  | NWrite nat nat | Grab nat | NCopy nat nat
datatype party = X | Y | N | C
datatype view_t = VPod "(nat \<times> nat option \<times> nat \<times> bool) option" | VNode "nat option list" "nat option list"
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
  "cmds r = concat (map (\<lambda>k. [Create k 0, Create k 1, Destroy k, NWrite k 1, NWrite k 2, NCopy k (1 - k)]) [0..<NSLOT])
     @ concat (map (\<lambda>o'. [Grow o', Shrink o'] @ (if interface_caps_only r then [] else [Grab o'])
          @ concat (map (\<lambda>a. [Write o' a 1, Write o' a 2]) [ABase, AGrow, AVirtio])) [0, 1])"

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
  of an encrypted virtio page only whether a message is there (nothing with padding); C sees
  which owner runs in which slot.\<close>
fun view :: "rules \<Rightarrow> party \<Rightarrow> state \<Rightarrow> view_t" where
  "view r N s = VNode (owner s) (map (map_option (\<lambda>f. let x = content s ! f; iv = Some f \<in> set (virtio s) in
       if crypto r \<and> iv \<and> pad r then 1 else if crypto r \<and> iv \<and> (x = 1 \<or> x = 2) then 1 else x)) (n_map s))"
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
  "vary_y (Write o' a v) = (if o' = 1 then Write o' a (3 - v) else Write o' a v)"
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

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init (cmds r) (step r) dec enc (structure_ok r)"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init (cmds r) (step r) \<Longrightarrow> structure_ok r s"
  unfolding inv_def by (rule inv_check_sound)

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sep_check init (cmds r) (step r) flows actor (view r) dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

definition sec :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sec r = sec_check init (cmds r) (step r) vary_y (view r) [X, N, C] dec enc"

theorem sec_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec r n i ks \<Longrightarrow> set cs \<subseteq> set (cmds r) \<Longrightarrow> u \<in> {X, N, C} \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (map vary_y cs))"
  unfolding sec_def by (drule sec_check_sound) auto

end
