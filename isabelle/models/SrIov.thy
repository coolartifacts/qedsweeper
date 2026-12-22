(* Pod I/O through SR-IOV virtual functions (src/models/sriov.rs): D11, P8. Two owners X and Y,
   the node VM N (which proposes the configuration of the device) and the control plane C;
   two pod slots, two virtual functions, two namespaces of a device. *)

theory SrIov
  imports Sweep
begin

definition NSLOT :: nat where "NSLOT = 2"
definition NVF :: nat where "NVF = 2"
definition NNS :: nat where "NNS = 2"

record state =
  owner :: "nat option list"
  frame :: "nat list"
  vf_slot :: "nat option list"
  vf_ns :: "nat option list"
  vf_dma :: "nat option list"
  vf_key :: "nat option list"
  vf_buf :: "nat list"
  ns :: "(nat \<times> nat option) list"   \<comment> \<open>content and the key it is encrypted with\<close>
  counter :: nat
  pf_ns :: "nat option"
  n_read :: nat

record rules =
  check_bind :: bool             \<comment> \<open>a function is bound only to its owner's namespace\<close>
  check_dma :: bool              \<comment> \<open>a function reaches only its pod's memory\<close>
  check_pf :: bool               \<comment> \<open>the physical function gets no namespace\<close>
  unbind_on_destroy :: bool
  reset_on_assign :: bool
  inline_crypto :: bool          \<comment> \<open>the device encrypts with the owner's key\<close>
  key_from_table :: bool         \<comment> \<open>the key comes from the table of owners, not from N\<close>
  counter_to_functions :: bool   \<comment> \<open>the device shows a shared counter to functions\<close>
  counter_to_pf :: bool          \<comment> \<open>... or to the physical function\<close>

definition correct :: rules where
  "correct = \<lparr>check_bind = True, check_dma = True, check_pf = True, unbind_on_destroy = True,
     reset_on_assign = True, inline_crypto = True, key_from_table = True, counter_to_functions = False,
     counter_to_pf = False\<rparr>"

datatype cmd = Create nat nat | Destroy nat | Bind nat nat | Dma nat nat | PfAttach nat | PfRead
  | Write nat nat | Store nat | Load nat
datatype party = X | Y | N | C
datatype view_t = VPod "(nat \<times> nat option \<times> nat option) option"
  | VNode "nat option list" "nat option list" "nat option list" "nat option" nat "nat option"
  | VCtl "nat option list"

definition slot_of :: "state \<Rightarrow> nat \<Rightarrow> nat option" where
  "slot_of s o' = find (\<lambda>k. owner s ! k = Some o') [0..<NSLOT]"
definition vf_of :: "state \<Rightarrow> nat \<Rightarrow> nat option" where
  "vf_of s k = find (\<lambda>v. vf_slot s ! v = Some k) [0..<NVF]"

text \<open>The function, namespace and memory a pod does I/O with.\<close>
definition io :: "state \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat) option" where
  "io s o' = (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow> (case vf_of s k of None \<Rightarrow> None | Some v \<Rightarrow>
     (case (vf_ns s ! v, vf_dma s ! v) of (Some n, Some f) \<Rightarrow> Some (v, n, f) | _ \<Rightarrow> None)))"

fun step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s (Create k o') = (if owner s ! k \<noteq> None \<or> slot_of s o' \<noteq> None then None else
     (case first_none (vf_slot s) of None \<Rightarrow> None | Some v \<Rightarrow>
       Some (s\<lparr>owner := (owner s)[k := Some o'], frame := (frame s)[k := 0], vf_slot := (vf_slot s)[v := Some k],
               vf_buf := (if reset_on_assign r then (vf_buf s)[v := 0] else vf_buf s)\<rparr>)))"
| "step r s (Destroy k) = (if owner s ! k = None then None else
     let s1 = s\<lparr>owner := (owner s)[k := None]\<rparr> in
     (case vf_of s1 k of None \<Rightarrow> Some s1 | Some v \<Rightarrow>
       let s2 = s1\<lparr>vf_slot := (vf_slot s1)[v := None]\<rparr> in
       Some (if unbind_on_destroy r then s2\<lparr>vf_ns := (vf_ns s2)[v := None], vf_key := (vf_key s2)[v := None],
                                            vf_dma := (vf_dma s2)[v := None]\<rparr> else s2)))"
| "step r s (Bind v n) = (case vf_slot s ! v of None \<Rightarrow> None | Some k \<Rightarrow>
     if check_bind r \<and> owner s ! k \<noteq> Some n then None else
     (case (if key_from_table r then owner s ! k else Some n) of None \<Rightarrow> None | Some key \<Rightarrow>
       Some (s\<lparr>vf_ns := (vf_ns s)[v := Some n], vf_key := (vf_key s)[v := Some key]\<rparr>)))"
| "step r s (Dma v f) = (case vf_slot s ! v of None \<Rightarrow> None | Some k \<Rightarrow>
     if check_dma r \<and> f \<noteq> k then None else Some (s\<lparr>vf_dma := (vf_dma s)[v := Some f]\<rparr>))"
| "step r s (PfAttach n) = (if check_pf r then None else Some (s\<lparr>pf_ns := Some n\<rparr>))"
| "step r s PfRead = (case pf_ns s of None \<Rightarrow> None | Some n \<Rightarrow>
     Some (s\<lparr>n_read := (case ns s ! n of (x, key) \<Rightarrow> if key \<noteq> None then 3 else x)\<rparr>))"
| "step r s (Write o' x) = (case slot_of s o' of None \<Rightarrow> None | Some k \<Rightarrow> Some (s\<lparr>frame := (frame s)[k := x]\<rparr>))"
| "step r s (Store o') = (case io s o' of None \<Rightarrow> None | Some (v, n, f) \<Rightarrow>
     let x = frame s ! f in
     Some (s\<lparr>ns := (ns s)[n := (x, if inline_crypto r then vf_key s ! v else None)], vf_buf := (vf_buf s)[v := x],
             counter := (if counter s = 0 then 1 else 0)\<rparr>))"
| "step r s (Load o') = (case io s o' of None \<Rightarrow> None | Some (v, n, f) \<Rightarrow>
     let (x0, key) = ns s ! n; x = (if key = None \<or> key = vf_key s ! v then x0 else 3) in
     Some (s\<lparr>frame := (frame s)[f := x], vf_buf := (vf_buf s)[v := x], counter := (if counter s = 0 then 1 else 0)\<rparr>))"

definition cmds :: "cmd list" where
  "cmds = [PfRead] @ concat (map (\<lambda>k. [Create k 0, Create k 1, Destroy k]) [0..<NSLOT])
     @ concat (map (\<lambda>f. map (Bind f) [0..<NNS] @ map (Dma f) [0..<NSLOT]) [0..<NVF])
     @ map PfAttach [0..<NNS]
     @ concat (map (\<lambda>o'. [Write o' 1, Write o' 2, Store o', Load o']) [0, 1])"

definition init :: state where
  "init = \<lparr>owner = replicate NSLOT None, frame = replicate NSLOT 0, vf_slot = replicate NVF None,
     vf_ns = replicate NVF None, vf_dma = replicate NVF None, vf_key = replicate NVF None,
     vf_buf = replicate NVF 0, ns = replicate NNS (0, None), counter = 0, pf_ns = None, n_read = 0\<rparr>"

fun actor :: "cmd \<Rightarrow> party" where
  "actor (Create _ _) = C" | "actor (Destroy _) = C"
| "actor (Bind _ _) = N" | "actor (Dma _ _) = N" | "actor (PfAttach _) = N" | "actor PfRead = N"
| "actor (Write o' _) = (if o' = 0 then X else Y)" | "actor (Store o') = (if o' = 0 then X else Y)"
| "actor (Load o') = (if o' = 0 then X else Y)"

fun view :: "rules \<Rightarrow> party \<Rightarrow> state \<Rightarrow> view_t" where
  "view r N s = VNode (vf_slot s) (vf_ns s) (vf_dma s) (pf_ns s) (n_read s) (if counter_to_pf r then Some (counter s) else None)"
| "view r C s = VCtl (owner s)"
| "view r p s = VPod (map_option (\<lambda>k. (frame s ! k, map_option (\<lambda>v. vf_buf s ! v) (vf_of s k),
                        if counter_to_functions r then Some (counter s) else None)) (slot_of s (if p = X then 0 else 1)))"

definition flows :: "party \<Rightarrow> party \<Rightarrow> bool" where
  "flows a b \<longleftrightarrow> a = b \<or> a = C \<or> (a = N \<and> (b = X \<or> b = Y))"

text \<open>P8: every binding of a function belongs to the pod it is assigned to; the physical function
  has no namespace.\<close>
definition structure_ok :: "state \<Rightarrow> bool" where
  "structure_ok s \<longleftrightarrow> (\<forall>v \<in> set [0..<NVF]. case vf_slot s ! v of
       Some k \<Rightarrow> (case vf_ns s ! v of None \<Rightarrow> True | Some n \<Rightarrow> Some n = owner s ! k)
               \<and> (case vf_key s ! v of None \<Rightarrow> True | Some key \<Rightarrow> Some key = owner s ! k)
               \<and> (case vf_dma s ! v of None \<Rightarrow> True | Some f \<Rightarrow> f = k)
     | None \<Rightarrow> vf_ns s ! v = None \<and> vf_key s ! v = None \<and> vf_dma s ! v = None) \<and> pf_ns s = None"

fun vary_x :: "cmd \<Rightarrow> cmd" where
  "vary_x (Write o' x) = (if o' = 0 then Write o' (3 - x) else Write o' x)"
| "vary_x c = c"

section \<open>Keys (not trusted)\<close>

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack (map (dopt id) (owner s) @ frame s @ map (dopt id) (vf_slot s) @ map (dopt id) (vf_ns s)
     @ map (dopt id) (vf_dma s) @ map (dopt id) (vf_key s) @ vf_buf s
     @ concat (map (\<lambda>(x, key). [x, dopt id key]) (ns s)) @ [counter s, dopt id (pf_ns s), n_read s])"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 21 k; at = dnth d; os = (\<lambda>i. map (\<lambda>j. gopt id (at (i + j))) [0..<2]) in
     \<lparr>owner = os 0, frame = [at 2, at 3], vf_slot = os 4, vf_ns = os 6, vf_dma = os 8, vf_key = os 10,
      vf_buf = [at 12, at 13], ns = [(at 14, gopt id (at 15)), (at 16, gopt id (at 17))], counter = at 18,
      pf_ns = gopt id (at 19), n_read = at 20\<rparr>)"

section \<open>Checks\<close>

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init cmds (step r) dec enc structure_ok"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init cmds (step r) \<Longrightarrow> structure_ok s"
  unfolding inv_def by (rule inv_check_sound)

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sep_check init cmds (step r) flows actor (view r) dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sep_check_sound)

definition sec :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sec r = sec_check init cmds (step r) vary_x (view r) [Y, N, C] dec enc"

theorem sec_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec r n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow> u \<in> {Y, N, C} \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (map vary_x cs))"
  unfolding sec_def by (drule sec_check_sound) auto

end
