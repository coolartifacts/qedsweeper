(* Pod I/O through SR-IOV virtual functions (src/models/sriov.rs): D11, P8. Two owners X and Y,
   the node VM N (which proposes the configuration of the device) and the control plane C;
   two pod slots, two virtual functions, two namespaces of a device. Contents of any size: owners
   write any value except 3, which stands for what is read without the right key; the checker runs
   with the values 0 to 3 (AnyValue.thy), and sep_any_sound and inv_any_sound hold for all. *)

theory SrIov
  imports AnyValue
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
     @ concat (map (\<lambda>o'. [Write o' 0, Write o' 1, Write o' 2, Store o', Load o']) [0, 1])"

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
  "vary_x (Write o' x) = (if o' = 0 then Write o' (if x = 1 then 2 else if x = 2 then 1 else x) else Write o' x)"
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

text \<open>What the step needs of a state, whatever its contents; the checker tests it in every state.\<close>
definition wf :: "state \<Rightarrow> bool" where
  "wf s \<longleftrightarrow> length (frame s) = NSLOT \<and> length (vf_buf s) = NVF \<and> length (ns s) = NNS
     \<and> length (vf_ns s) = NVF \<and> length (vf_dma s) = NVF
     \<and> list_all (pred_option (\<lambda>n. n < NNS)) (vf_ns s) \<and> pred_option (\<lambda>n. n < NNS) (pf_ns s)
     \<and> list_all (pred_option (\<lambda>f. f < NSLOT)) (vf_dma s)"

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init cmds (step r) dec enc (\<lambda>s. structure_ok s \<and> wf s)"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init cmds (step r) \<Longrightarrow> structure_ok s"
proof -
  assume n: "0 < n" and chk: "\<forall>i < n. inv r n i ks" and s: "s \<in> reach init cmds (step r)"
  have "structure_ok s \<and> wf s" by (rule inv_check_sound[OF n chk[unfolded inv_def] s])
  then show ?thesis by simp
qed

definition sep :: "rules \<Rightarrow> party \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sep r = sepw_check init cmds (step r) flows actor (view r) wf dec enc"

theorem sep_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def by (rule sepw_check_sound)

definition sec :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "sec r = sec_check init cmds (step r) vary_x (view r) [Y, N, C] dec enc"

theorem sec_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sec r n i ks \<Longrightarrow> set cs \<subseteq> set cmds \<Longrightarrow> u \<in> {Y, N, C} \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (map vary_x cs))"
  unfolding sec_def by (drule sec_check_sound) auto


section \<open>Values of any size\<close>

definition K :: "nat set" where "K = {0, 3}"

interpretation lab: labels K 1 2 by standard (auto simp: K_def)

definition ren :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "ren a = cls K 1 2 a"

lemma ren_0 [simp]: "ren a 0 = 0" and ren_3 [simp]: "ren a 3 = 3"
  and ren_eq0 [simp]: "ren a x = 0 \<longleftrightarrow> x = 0" and ren_eq3 [simp]: "ren a x = 3 \<longleftrightarrow> x = 3"
  and ren_gt0 [simp]: "0 < ren a x \<longleftrightarrow> 0 < x"
  and ren_not3: "x \<noteq> 3 \<Longrightarrow> ren a x \<in> {0, 1, 2}"
  by (auto simp: ren_def cls_def K_def)

lemma ren_sep: "(\<forall>a. ren a x = ren a y) \<Longrightarrow> x = y"
  unfolding ren_def by (rule lab.h_sep)

lemma ren_sep_opt: "(\<forall>a. map_option (ren a) p = map_option (ren a) q) \<Longrightarrow> p = q"
  by (erule sep_opt) (erule ren_sep)

definition rns :: "nat \<Rightarrow> nat \<times> nat option \<Rightarrow> nat \<times> nat option" where "rns a p = (ren a (fst p), snd p)"

definition rs :: "nat \<Rightarrow> state \<Rightarrow> state" where
  "rs a s = s\<lparr>frame := map (ren a) (frame s), vf_buf := map (ren a) (vf_buf s), ns := map (rns a) (ns s),
     n_read := ren a (n_read s)\<rparr>"

fun rc :: "nat \<Rightarrow> cmd \<Rightarrow> cmd" where
  "rc a (Write o' x) = Write o' (ren a x)"
| "rc a c = c"

text \<open>The commands of the real model: those of the checker, with any value but 3 written.\<close>
definition real :: "cmd \<Rightarrow> bool" where
  "real c \<longleftrightarrow> c \<in> set cmds \<or> (\<exists>o' x. c = Write o' x \<and> o' < 2 \<and> x \<noteq> 3)"

lemma rs_simps [simp]: "frame (rs a s) = map (ren a) (frame s)" "vf_buf (rs a s) = map (ren a) (vf_buf s)"
  "ns (rs a s) = map (rns a) (ns s)" "n_read (rs a s) = ren a (n_read s)"
  "owner (rs a s) = owner s" "vf_slot (rs a s) = vf_slot s" "vf_ns (rs a s) = vf_ns s" "vf_dma (rs a s) = vf_dma s"
  "vf_key (rs a s) = vf_key s" "counter (rs a s) = counter s" "pf_ns (rs a s) = pf_ns s"
  by (simp_all add: rs_def)

lemma rs_upd [simp]: "rs a (s\<lparr>owner := x1\<rparr>) = (rs a s)\<lparr>owner := x1\<rparr>"
  "rs a (s\<lparr>vf_slot := x2\<rparr>) = (rs a s)\<lparr>vf_slot := x2\<rparr>" "rs a (s\<lparr>vf_ns := x3\<rparr>) = (rs a s)\<lparr>vf_ns := x3\<rparr>"
  "rs a (s\<lparr>vf_dma := x4\<rparr>) = (rs a s)\<lparr>vf_dma := x4\<rparr>" "rs a (s\<lparr>vf_key := x5\<rparr>) = (rs a s)\<lparr>vf_key := x5\<rparr>"
  "rs a (s\<lparr>counter := x6\<rparr>) = (rs a s)\<lparr>counter := x6\<rparr>" "rs a (s\<lparr>pf_ns := x7\<rparr>) = (rs a s)\<lparr>pf_ns := x7\<rparr>"
  "rs a (s\<lparr>frame := y1\<rparr>) = (rs a s)\<lparr>frame := map (ren a) y1\<rparr>"
  "rs a (s\<lparr>vf_buf := y2\<rparr>) = (rs a s)\<lparr>vf_buf := map (ren a) y2\<rparr>"
  "rs a (s\<lparr>ns := y3\<rparr>) = (rs a s)\<lparr>ns := map (rns a) y3\<rparr>"
  "rs a (s\<lparr>n_read := y4\<rparr>) = (rs a s)\<lparr>n_read := ren a y4\<rparr>"
  by (simp_all add: rs_def)

lemma wf_rs [simp]: "wf (rs a s) = wf s"
  by (simp add: wf_def)

lemma structure_rs [simp]: "structure_ok (rs a s) = structure_ok s"
  by (simp add: structure_ok_def cong: option.case_cong)

lemma slot_rs [simp]: "slot_of (rs a s) o' = slot_of s o'"
  by (simp add: slot_of_def)

lemma vf_rs [simp]: "vf_of (rs a s) k = vf_of s k"
  by (simp add: vf_of_def)

lemma io_rs [simp]: "io (rs a s) o' = io s o'"
  by (simp add: io_def cong: option.case_cong)

lemma vf_owner [simp]: "vf_of (s\<lparr>owner := x\<rparr>) k = vf_of s k"
  by (simp add: vf_of_def)

lemma rns_simps [simp]: "rns a (x, k) = (ren a x, k)"
  by (simp add: rns_def)

lemma io_lt:
  assumes w: "wf s" and io: "io s o' = Some (v, n, f)"
  shows "v < NVF" "n < length (ns s)" "f < length (frame s)"
proof -
  obtain k where k: "slot_of s o' = Some k" and v: "vf_of s k = Some v"
    and nf: "vf_ns s ! v = Some n" "vf_dma s ! v = Some f"
    using io by (auto simp: io_def split: option.splits)
  show v': "v < NVF" using v by (auto simp: vf_of_def dest: find_Some_iff[THEN iffD1])
  then have l: "v < length (vf_ns s)" "v < length (vf_dma s)" using w by (simp_all add: wf_def)
  have "pred_option (\<lambda>n. n < NNS) (vf_ns s ! v)" using w nth_mem[OF l(1)] by (auto simp: wf_def list_all_iff)
  then show "n < length (ns s)" using nf w by (simp add: wf_def)
  have "pred_option (\<lambda>f. f < NSLOT) (vf_dma s ! v)" using w nth_mem[OF l(2)] by (auto simp: wf_def list_all_iff)
  then show "f < length (frame s)" using nf w by (simp add: wf_def)
qed

lemma edge:
  assumes w: "wf s" and c: "real c"
  shows "step r (rs a s) (rc a c) = map_option (rs a) (step r s c)"
proof (cases c)
  case (Create k o') then show ?thesis by (auto simp: map_update split: option.splits)
next
  case (Destroy k) then show ?thesis by (auto simp: Let_def split: option.splits)
next
  case (Bind v n) then show ?thesis by (auto split: option.splits)
next
  case (Dma v f) then show ?thesis by (auto split: option.splits)
next
  case (PfAttach n) then show ?thesis by simp
next
  case PfRead
  show ?thesis
  proof (cases "pf_ns s")
    case (Some n)
    have "n < length (ns s)" using w Some by (simp add: wf_def)
    then show ?thesis using PfRead Some by (cases "ns s ! n") auto
  qed (use PfRead in simp)
next
  case (Write o' x) then show ?thesis by (auto simp: map_update split: option.splits)
next
  case (Store o')
  show ?thesis
  proof (cases "io s o'")
    case (Some p)
    obtain v n f where p: "p = (v, n, f)" by (cases p)
    have "f < length (frame s)" using io_lt[OF w Some[unfolded p]] by simp
    then show ?thesis using Store Some p by (simp add: map_update Let_def)
  qed (use Store in simp)
next
  case (Load o')
  show ?thesis
  proof (cases "io s o'")
    case (Some p)
    obtain v n f where p: "p = (v, n, f)" by (cases p)
    have "n < length (ns s)" using io_lt[OF w Some[unfolded p]] by simp
    then show ?thesis using Load Some p by (cases "ns s ! n") (auto simp: map_update Let_def)
  qed (use Load in simp)
qed

lemma rc_cover: "real c \<Longrightarrow> rc a c \<in> set cmds"
proof -
  assume c: "real c"
  show ?thesis
  proof (cases c)
    case (Write o' x)
    then have "o' < 2" "x \<noteq> 3" using c by (auto simp: real_def cmds_def NSLOT_def NVF_def NNS_def)
    then show ?thesis using Write ren_not3[of x a] by (auto simp: cmds_def)
  qed (use c in \<open>auto simp: real_def\<close>)
qed

lemma actor_rc [simp]: "actor (rc a c) = actor c"
  by (cases c) simp_all

fun rview :: "(nat \<Rightarrow> nat) \<Rightarrow> view_t \<Rightarrow> view_t" where
  "rview f (VPod p) = VPod (map_option (\<lambda>(x, b, cn). (f x, map_option f b, cn)) p)"
| "rview f (VNode a b c d e g) = VNode a b c d (f e) g"
| "rview f (VCtl os) = VCtl os"

lemma slot_lt: "slot_of s o' = Some k \<Longrightarrow> k < NSLOT"
  by (auto simp: slot_of_def dest: find_Some_iff[THEN iffD1])

lemma vf_lt: "vf_of s k = Some v \<Longrightarrow> v < NVF"
  by (auto simp: vf_of_def dest: find_Some_iff[THEN iffD1])

lemma view_rs:
  assumes w: "wf s"
  shows "view r u (rs a s) = rview (ren a) (view r u s)"
proof (cases u)
  case N then show ?thesis by simp
next
  case C then show ?thesis by simp
next
  case X
  show ?thesis
  proof (cases "slot_of s 0")
    case (Some k)
    then have "k < length (frame s)" using w slot_lt by (simp add: wf_def)
    moreover have "v < length (vf_buf s)" if "vf_of s k = Some v" for v using w vf_lt[OF that] by (simp add: wf_def)
    ultimately show ?thesis using X Some by (cases "vf_of s k") auto
  qed (use X in simp)
next
  case Y
  show ?thesis
  proof (cases "slot_of s 1")
    case (Some k)
    then have "k < length (frame s)" using w slot_lt by (simp add: wf_def)
    moreover have "v < length (vf_buf s)" if "vf_of s k = Some v" for v using w vf_lt[OF that] by (simp add: wf_def)
    ultimately show ?thesis using Y Some by (cases "vf_of s k") auto
  qed (use Y in simp)
qed

lemma rview_sep: "(\<forall>a. rview (ren a) v = rview (ren a) w) \<Longrightarrow> v = w"
proof (cases v; cases w)
  fix p q assume all: "\<forall>a. rview (ren a) v = rview (ren a) w" and v: "v = VPod p" and w: "w = VPod q"
  have "\<forall>a. map_option (\<lambda>(x, b, cn). (ren a x, map_option (ren a) b, cn)) p
           = map_option (\<lambda>(x, b, cn). (ren a x, map_option (ren a) b, cn)) q"
    using all v w by simp
  then have "p = q"
  proof (rule sep_opt)
    fix y z :: "nat \<times> nat option \<times> nat option"
    assume e: "\<forall>a. (case y of (x, b, cn) \<Rightarrow> (ren a x, map_option (ren a) b, cn))
                  = (case z of (x, b, cn) \<Rightarrow> (ren a x, map_option (ren a) b, cn))"
    obtain x b cn where y: "y = (x, b, cn)" by (cases y) blast
    obtain x' b' cn' where z: "z = (x', b', cn')" by (cases z) blast
    have "x = x'" by (rule ren_sep) (use e y z in simp)
    moreover have "b = b'" by (rule ren_sep_opt) (use e y z in simp)
    moreover have "cn = cn'" using e y z by simp
    ultimately show "y = z" using y z by simp
  qed
  then show "v = w" using v w by simp
next
  fix a1 b1 c1 d1 e1 g1 a2 b2 c2 d2 e2 g2
  assume all: "\<forall>a. rview (ren a) v = rview (ren a) w" and v: "v = VNode a1 b1 c1 d1 e1 g1" and w: "w = VNode a2 b2 c2 d2 e2 g2"
  have "e1 = e2" by (rule ren_sep) (use all v w in simp)
  then show "v = w" using all v w by simp
qed (auto)

text \<open>For any contents the owners write (other than 3), in any order.\<close>
theorem sep_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. sep r u n i ks \<Longrightarrow> \<forall>c \<in> set cs. real c \<Longrightarrow>
   view r u (run init (step r) cs) = view r u (run init (step r) (purge flows actor u cs))"
  unfolding sep_def
proof (rule sep_any[where rs = rs and rc = rc and real = real])
  show "\<And>a. rs a init = init" by (simp add: init_def rs_def)
  show "\<And>a c. real c \<Longrightarrow> rc a c \<in> set cmds" by (rule rc_cover)
  show "\<And>a s c. wf s \<Longrightarrow> real c \<Longrightarrow> step r (rs a s) (rc a c) = map_option (rs a) (step r s c)" by (rule edge)
  show "\<And>s t. wf s \<Longrightarrow> wf t \<Longrightarrow> (\<forall>a. view r u (rs a s) = view r u (rs a t)) \<Longrightarrow> view r u s = view r u t"
    using view_rs rview_sep by metis
qed auto

theorem inv_any_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> \<forall>c \<in> set cs. real c \<Longrightarrow> s \<in> reach init cs (step r) \<Longrightarrow> structure_ok s"
  unfolding inv_def
proof (rule inv_any[where rs = "rs 0" and rc = "rc 0" and real = real and wfs = wf])
  show "rs 0 init = init" by (simp add: init_def rs_def)
  show "\<And>c. real c \<Longrightarrow> rc 0 c \<in> set cmds" by (rule rc_cover)
  show "\<And>s c. wf s \<Longrightarrow> real c \<Longrightarrow> step r (rs 0 s) (rc 0 c) = map_option (rs 0) (step r s c)" by (rule edge)
qed simp_all

end
