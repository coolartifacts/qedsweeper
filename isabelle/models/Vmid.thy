(* The VMID allocator of Linux KVM on arm64 (arch/arm64/kvm/vmid.c) and its callers, after
   commit fa808ed4e199 (src/models/vmid.rs). Two CPUs, four VMs, five vCPU threads, VMID
   indexes 1..3. Each atomic access is one step. Generations are labels, renamed in order of
   appearance after every step; variables that are no longer read are reset (dead); with sym,
   the state is the smallest of its 12 copies with VMs 1..3 and the CPUs renamed. These
   reductions are part of this model; that they lose nothing is proven in vmid2/VmidReduce.thy
   (vmid_real_sound). *)

theory Vmid
  imports Sweep
begin

definition NCPU :: nat where "NCPU = 2"
definition NIDX :: nat where "NIDX = 4"
definition NVM :: nat where "NVM = 4"
definition VCPU_VM :: "nat list" where "VCPU_VM = [0, 0, 1, 2, 3]"
definition NT :: nat where "NT = 5"

record vmid = vg :: nat  vi :: nat
definition ZERO :: vmid where "ZERO = \<lparr>vg = 0, vi = 0\<rparr>"
definition INVALID :: vmid where "INVALID = \<lparr>vg = 1, vi = 0\<rparr>"

datatype pc = Off | Loaded | ReadId | ReadActive | Check | Cmpxchg | Lock | Reread | NewVmid | RollGen
  | RollFlush nat | RollTlbi | SetActive | LoadVttbr | Guest

record thr_r = cpu :: "nat option"  tpc :: pc  tv :: vmid  told :: vmid  updated :: bool

record state =
  gen :: nat
  ids :: "vmid list"
  active :: "vmid list"
  reserved :: "vmid list"
  bitmap :: nat
  cur_idx :: nat
  locked :: bool
  vttbr :: "vmid list"
  tlb :: "nat list"
  thr :: "thr_r list"
  zero_flag :: bool
  stale :: bool
  shared :: bool

record rules =
  fixed :: bool               \<comment> \<open>after commit fa808ed4\<close>
  check_old_nonzero :: bool
  sym :: bool
  tlbi_on_rollover :: bool
  keep_reserved :: bool

definition fixed_r :: rules where
  "fixed_r = \<lparr>fixed = True, check_old_nonzero = True, sym = True, tlbi_on_rollover = True, keep_reserved = True\<rparr>"

datatype cmd = SchedIn nat nat | Preempt nat | Next nat | Fill nat | Flush nat nat

text \<open>No VMID 0 and no other VM's TLB entries when a guest runs; no two VMs run with one index;
  no two VMs hold the same VMID in the current generation.\<close>
definition ok :: "state \<Rightarrow> bool" where
  "ok s \<longleftrightarrow> \<not> zero_flag s \<and> \<not> stale s \<and> \<not> shared s \<and>
     (\<forall>a \<in> set [0..<NVM]. \<forall>b \<in> set [0..<a]. \<not> (ids s ! a = ids s ! b \<and> vg (ids s ! a) = gen s))"

definition tbit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "tbit i v = i * NVM + v"

section \<open>The reductions\<close>

definition dead :: "state \<Rightarrow> state" where
  "dead s = (let ts = map (\<lambda>x. x\<lparr>
       tv := (if tpc x \<in> {ReadActive, Check, Cmpxchg, SetActive} then tv x else ZERO),
       told := (if tpc x \<in> {Check, Cmpxchg} then told x else ZERO),
       updated := (if (case tpc x of RollFlush _ \<Rightarrow> True | p \<Rightarrow> p \<in> {NewVmid, RollGen, RollTlbi, SetActive, LoadVttbr})
                   then updated x else False)\<rparr>) (thr s) in
     s\<lparr>thr := ts, vttbr := map (\<lambda>c. if (\<exists>x \<in> set ts. cpu x = Some c) then vttbr s ! c else ZERO) [0..<NCPU]\<rparr>)"

definition permute :: "state \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> state" where
  "permute s p swap = (let vm = (\<lambda>v. if v = 0 then 0 else p ! (v - 1)); cp = (\<lambda>c. if swap then NCPU - 1 - c else c);
     mv = (\<lambda>xs. foldl (\<lambda>r c. r[cp c := xs ! c]) xs [0..<NCPU]);
     ptlb = (\<lambda>m. foldl (\<lambda>a (i, v). if has m (tbit i v) then add a (tbit i (vm v)) else a) 0
                  (List.product [0..<NIDX] [0..<NVM]));
     pt = (\<lambda>x. x\<lparr>cpu := map_option cp (cpu x),
                 tpc := (case tpc x of RollFlush m \<Rightarrow> RollFlush (foldl (\<lambda>a k. if has m k then add a (cp k) else a) 0 [0..<NCPU])
                         | q \<Rightarrow> q)\<rparr>) in
     s\<lparr>ids := foldl (\<lambda>r v. r[vm v := ids s ! v]) (ids s) [0..<NVM],
       active := mv (active s), reserved := mv (reserved s), vttbr := mv (vttbr s),
       tlb := foldl (\<lambda>r c. r[cp c := ptlb (tlb s ! c)]) (tlb s) [0..<NCPU],
       thr := foldl (\<lambda>r t. r[(if t < 2 then t else vm (VCPU_VM ! t) + 1) := pt (thr s ! t)]) (thr s) [0..<NT]\<rparr>)"

fun idx :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "idx [] x = 0" | "idx (y # ys) x = (if x = y then 0 else Suc (idx ys x))"

definition canon_gen :: "state \<Rightarrow> state" where
  "canon_gen s = (let gs = [gen s] @ map vg (ids s) @ map vg (active s) @ map vg (reserved s) @ map vg (vttbr s)
         @ concat (map (\<lambda>x. [vg (tv x), vg (told x)]) (thr s));
       fs = rev (remdups (rev (filter (\<lambda>g. 2 \<le> g) gs)));  \<comment> \<open>in order of first appearance\<close>
       f = (\<lambda>g. if g < 2 then g else 2 + idx fs g);
       fv = (\<lambda>v. v\<lparr>vg := f (vg v)\<rparr>) in
     s\<lparr>gen := f (gen s), ids := map fv (ids s), active := map fv (active s), reserved := map fv (reserved s),
       vttbr := map fv (vttbr s), thr := map (\<lambda>x. x\<lparr>tv := fv (tv x), told := fv (told x)\<rparr>) (thr s)\<rparr>)"

fun pc_code :: "pc \<Rightarrow> nat" where
  "pc_code Off = 0" | "pc_code Loaded = 1" | "pc_code ReadId = 2" | "pc_code ReadActive = 3" | "pc_code Check = 4"
| "pc_code Cmpxchg = 5" | "pc_code Lock = 6" | "pc_code Reread = 7" | "pc_code NewVmid = 8" | "pc_code RollGen = 9"
| "pc_code (RollFlush m) = 10 + m" | "pc_code RollTlbi = 14" | "pc_code SetActive = 15" | "pc_code LoadVttbr = 16"
| "pc_code Guest = 17"

definition dvm :: "vmid \<Rightarrow> nat list" where "dvm v = [vg v, vi v]"
definition dthr :: "thr_r \<Rightarrow> nat list" where
  "dthr x = [dopt id (cpu x), pc_code (tpc x)] @ dvm (tv x) @ dvm (told x) @ [dbool (updated x)]"

text \<open>The order in which the smallest copy is chosen (the order Rust derives for its state).\<close>
definition ordkey :: "state \<Rightarrow> nat list" where
  "ordkey s = [gen s] @ concat (map dvm (ids s)) @ concat (map dvm (active s)) @ concat (map dvm (reserved s))
     @ [bitmap s, cur_idx s, dbool (locked s)] @ concat (map dvm (vttbr s)) @ tlb s @ concat (map dthr (thr s))
     @ map dbool [zero_flag s, stale s, shared s]"

fun lexle :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "lexle [] ys = True" | "lexle (x # xs) [] = False"
| "lexle (x # xs) (y # ys) = (x < y \<or> (x = y \<and> lexle xs ys))"

definition perms :: "nat list list" where
  "perms = [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]]"

definition canon :: "rules \<Rightarrow> state \<Rightarrow> state" where
  "canon r s = (let d = dead s in if \<not> sym r then canon_gen d else
     (case concat (map (\<lambda>p. map (\<lambda>sw. canon_gen (permute d p sw)) [False, True]) perms) of
        [] \<Rightarrow> d | c # cs \<Rightarrow> foldl (\<lambda>b x. if lexle (ordkey b) (ordkey x) then b else x) c cs))"

section \<open>The steps\<close>

definition vm_of :: "nat \<Rightarrow> nat" where "vm_of t = VCPU_VM ! t"
definition set_thr :: "state \<Rightarrow> nat \<Rightarrow> thr_r \<Rightarrow> state" where "set_thr s t x = s\<lparr>thr := (thr s)[t := x]\<rparr>"
definition set_pc :: "state \<Rightarrow> nat \<Rightarrow> pc \<Rightarrow> state" where "set_pc s t p = set_thr s t ((thr s ! t)\<lparr>tpc := p\<rparr>)"

definition alloc_from :: "state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (state \<times> vmid) option" where
  "alloc_from s vm from = map_option (\<lambda>i. let v = \<lparr>vg = gen s, vi = i\<rparr> in
       (s\<lparr>bitmap := add (bitmap s) i, cur_idx := i, ids := (ids s)[vm := v]\<rparr>, v))
     (find (\<lambda>i. \<not> has (bitmap s) i) [from..<NIDX])"

definition run_guest :: "state \<Rightarrow> nat \<Rightarrow> state" where
  "run_guest s t = (let c = dflt 0 (cpu (thr s ! t)); vm = vm_of t; i = vi (vttbr s ! c) in
     s\<lparr>zero_flag := (zero_flag s \<or> i = 0),
       stale := (stale s \<or> (\<exists>b \<in> set [0..<NVM]. b \<noteq> vm \<and> has (tlb s ! c) (tbit i b))),
       tlb := (tlb s)[c := add (tlb s ! c) (tbit i vm)]\<rparr>)"

text \<open>The guest of thread t starts running on CPU c: note whether another VM runs with the same index.\<close>
definition enter :: "state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> state" where
  "enter s t c = (let s1 = set_pc s t Guest;
       sh = (\<exists>u \<in> set [0..<NT]. u \<noteq> t \<and> tpc (thr s1 ! u) = Guest \<and> vm_of u \<noteq> vm_of t
              \<and> vi (vttbr s1 ! dflt 0 (cpu (thr s1 ! u))) = vi (vttbr s1 ! c)) in
     run_guest (s1\<lparr>shared := (shared s1 \<or> sh)\<rparr>) t)"

definition thr0 :: thr_r where "thr0 = \<lparr>cpu = None, tpc = Off, tv = ZERO, told = ZERO, updated = False\<rparr>"

definition next_step :: "rules \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> state option" where
  "next_step r s t c = (let vm = vm_of t; th = thr s ! t in case tpc th of
     Off \<Rightarrow> None
   | Loaded \<Rightarrow> Some (if fixed r then enter s t c else set_pc s t ReadId)
   | ReadId \<Rightarrow> Some (set_thr s t (th\<lparr>tv := ids s ! vm, updated := False, tpc := ReadActive\<rparr>))
   | ReadActive \<Rightarrow> Some (set_thr s t (th\<lparr>told := active s ! c, tpc := Check\<rparr>))
   | Check \<Rightarrow> (let ok_old = (\<not> check_old_nonzero r \<or> told th \<noteq> ZERO) in
       Some (set_pc s t (if ok_old \<and> vg (tv th) = gen s then Cmpxchg else Lock)))
   | Cmpxchg \<Rightarrow> (let prev = active s ! c;
         s1 = (if prev = told th then s\<lparr>active := (active s)[c := tv th]\<rparr> else s) in
       Some (set_pc s1 t (if prev \<noteq> ZERO then LoadVttbr else Lock)))
   | Lock \<Rightarrow> (if locked s then None else Some (set_pc (s\<lparr>locked := True\<rparr>) t Reread))
   | Reread \<Rightarrow> Some (set_thr s t (th\<lparr>tv := ids s ! vm, tpc := (if vg (ids s ! vm) = gen s then SetActive else NewVmid)\<rparr>))
   | NewVmid \<Rightarrow> (let s0 = set_thr s t (th\<lparr>updated := True\<rparr>); v = ids s0 ! vm; nv = \<lparr>vg = gen s0, vi = vi v\<rparr>;
         hit = (\<exists>k \<in> set [0..<NCPU]. reserved s0 ! k = v);
         s1 = s0\<lparr>reserved := map (\<lambda>x. if x = v then nv else x) (reserved s0)\<rparr> in
       if v \<noteq> ZERO \<and> (hit \<or> \<not> has (bitmap s0) (vi v)) then
         Some (set_thr (s1\<lparr>bitmap := add (bitmap s1) (vi v), ids := (ids s1)[vm := nv]\<rparr>) t
                       ((thr s1 ! t)\<lparr>tv := nv, tpc := SetActive\<rparr>))
       else (let s2 = (if v \<noteq> ZERO then s1 else s0) in
         case alloc_from s2 vm (cur_idx s2) of
           Some (s3, w) \<Rightarrow> Some (set_thr s3 t ((thr s3 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>))
         | None \<Rightarrow> Some (set_pc s2 t RollGen)))
   | RollGen \<Rightarrow> Some (set_pc (s\<lparr>gen := 255, bitmap := 0\<rparr>) t (RollFlush 0))
   | RollFlush _ \<Rightarrow> None
   | RollTlbi \<Rightarrow> (let s1 = (if tlbi_on_rollover r then s\<lparr>tlb := replicate NCPU 0\<rparr> else s) in
       case alloc_from s1 vm 1 of None \<Rightarrow> None
       | Some (s2, w) \<Rightarrow> Some (set_thr s2 t ((thr s2 ! t)\<lparr>tv := w, tpc := SetActive\<rparr>)))
   | SetActive \<Rightarrow> Some (set_pc (s\<lparr>active := (active s)[c := tv th], locked := False\<rparr>) t LoadVttbr)
   | LoadVttbr \<Rightarrow> (let s1 = (if fixed r \<or> updated th then s\<lparr>vttbr := (vttbr s)[c := ids s ! vm]\<rparr> else s) in
       Some (if fixed r then set_pc s1 t Loaded else enter s1 t c))
   | Guest \<Rightarrow> Some (set_pc s t Loaded))"

fun step0 :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step0 r s (SchedIn t c) = (if tpc (thr s ! t) \<noteq> Off \<or> (\<exists>x \<in> set (thr s). cpu x = Some c) then None else
     let x = (thr s ! t)\<lparr>cpu := Some c\<rparr> in
     Some (if fixed r then set_thr s t (x\<lparr>tpc := ReadId\<rparr>)
           else set_thr (s\<lparr>vttbr := (vttbr s)[c := ids s ! vm_of t]\<rparr>) t (x\<lparr>tpc := Loaded\<rparr>)))"
| "step0 r s (Preempt t) = (if tpc (thr s ! t) \<noteq> Loaded then None else
     let c = dflt 0 (cpu (thr s ! t)) in Some (set_thr (s\<lparr>active := (active s)[c := INVALID]\<rparr>) t thr0))"
| "step0 r s (Fill t) = (if tpc (thr s ! t) \<noteq> Guest then None else Some (run_guest s t))"
| "step0 r s (Flush t k) = (case tpc (thr s ! t) of
     RollFlush m \<Rightarrow> if has m k then None else
       (let done = add m k; x0 = active s ! k; x = (if x0 = ZERO \<and> keep_reserved r then reserved s ! k else x0) in
        Some (set_pc (s\<lparr>active := (active s)[k := ZERO], bitmap := add (bitmap s) (vi x), reserved := (reserved s)[k := x]\<rparr>) t
                     (if done = 2 ^ NCPU - 1 then RollTlbi else RollFlush done)))
   | _ \<Rightarrow> None)"
| "step0 r s (Next t) = (case cpu (thr s ! t) of None \<Rightarrow> None | Some c \<Rightarrow> next_step r s t c)"

definition step :: "rules \<Rightarrow> state \<Rightarrow> cmd \<Rightarrow> state option" where
  "step r s c = map_option (canon r) (step0 r s c)"

definition cmds :: "cmd list" where
  "cmds = concat (map (\<lambda>t. map (SchedIn t) [0..<NCPU] @ [Preempt t, Next t, Fill t] @ map (Flush t) [0..<NCPU]) [0..<NT])"

definition init :: state where
  "init = \<lparr>gen = 1, ids = replicate NVM ZERO, active = replicate NCPU ZERO, reserved = replicate NCPU ZERO,
     bitmap = 0, cur_idx = 1, locked = False, vttbr = replicate NCPU ZERO, tlb = replicate NCPU 0,
     thr = replicate NT thr0, zero_flag = False, stale = False, shared = False\<rparr>"

section \<open>Keys (not trusted)\<close>

definition gpc :: "nat \<Rightarrow> pc" where
  "gpc d = (if d \<le> 9 then [Off, Loaded, ReadId, ReadActive, Check, Cmpxchg, Lock, Reread, NewVmid, RollGen] ! d
     else if d \<le> 13 then RollFlush (d - 10) else [RollTlbi, SetActive, LoadVttbr, Guest] ! (d - 14))"

definition enc :: "state \<Rightarrow> integer" where
  "enc s = pack ([gen s] @ concat (map dvm (ids s)) @ concat (map dvm (active s)) @ concat (map dvm (reserved s))
     @ [bitmap s, cur_idx s, dbool (locked s)] @ concat (map dvm (vttbr s))
     @ concat (map (\<lambda>x. [x mod 256, x div 256]) (tlb s)) @ concat (map dthr (thr s))
     @ map dbool [zero_flag s, stale s, shared s])"

definition dec :: "integer \<Rightarrow> state" where
  "dec k = (let d = unpack 66 k; at = dnth d; gv = (\<lambda>i. \<lparr>vg = at i, vi = at (i + 1)\<rparr>);
     vs = (\<lambda>i m. map (\<lambda>j. gv (i + 2 * j)) [0..<m]);
     gt = (\<lambda>i. \<lparr>cpu = gopt id (at i), tpc = gpc (at (i + 1)), tv = gv (i + 2), told = gv (i + 4), updated = gbool (at (i + 6))\<rparr>) in
     \<lparr>gen = at 0, ids = vs 1 4, active = vs 9 2, reserved = vs 13 2, bitmap = at 17, cur_idx = at 18,
      locked = gbool (at 19), vttbr = vs 20 2, tlb = [at 24 + 256 * at 25, at 26 + 256 * at 27],
      thr = map (\<lambda>j. gt (28 + 7 * j)) [0..<5], zero_flag = gbool (at 63), stale = gbool (at 64), shared = gbool (at 65)\<rparr>)"

text \<open>For testing the port only (not used by the checks): the keys of the successors.\<close>
definition succ_keys :: "integer \<Rightarrow> integer list" where
  "succ_keys k = map enc (List.map_filter (step fixed_r (dec k)) cmds)"

section \<open>Checks\<close>

definition inv :: "rules \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool" where
  "inv r = inv_check init cmds (step r) dec enc ok"

theorem inv_sound:
  "0 < n \<Longrightarrow> \<forall>i < n. inv r n i ks \<Longrightarrow> s \<in> reach init cmds (step r) \<Longrightarrow> ok s"
  unfolding inv_def by (rule inv_check_sound)

end
