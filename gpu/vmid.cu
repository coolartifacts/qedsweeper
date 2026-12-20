// GPU search for the VMID allocator model (src/models/vmid.rs).
//
// step, dead, permute, canon_gen and the packed layout must match the Rust model. Every GPU
// result is checked on the CPU: each step against the Rust step (vm_gpu_step), the number of
// states against the CPU search, and proven results by the CPU checker.
//
// The search stops where the property first breaks (a broken state is not expanded), as
// `all_counterexamples` does, and counts every step into a broken state. States are 206 bits,
// kept as four 64-bit words. The hash table holds a fingerprint and the index of each state in
// the list: a slot is first locked, then the state is written, then the index is published.

#include <cuda_runtime.h>
#include <stdint.h>
#include <string.h>

#define NCPU 2
#define NVM 4
#define NT 5
#define NIDX 4
#define PER_T 7
#define NCMD (NT * PER_T)

enum {
    OFF, LOADED, READID, READACTIVE, CHECK, CMPXCHG, LOCK, REREAD, NEWVMID, ROLLGEN,
    ROLLFLUSH0, ROLLFLUSH1, ROLLFLUSH2, ROLLFLUSH3, ROLLTLBI, SETACTIVE, LOADVTTBR, GUEST
};

extern "C" {
struct VmParams {
    int fixed, check_old_nonzero, tlbi, keep_reserved, prop, sym;  // prop: 0 isolated, 1 unique, 2 not shared
};
struct VmResult {
    unsigned long long states, breaks, broken;
    unsigned int levels;
    int status;  // 0 complete, 2 capacity reached, 3 a generation label does not fit
    unsigned int violation;
};
}

struct Vm {
    uint8_t g, i;
};
struct Th {
    uint8_t cpu;  // 0 none, 1 + cpu
    uint8_t pc, upd;
    Vm v, old;
};
struct St {
    uint8_t gen;
    Vm id[NVM], active[NCPU], reserved[NCPU], vttbr[NCPU];
    uint8_t map, cur, lock;
    uint16_t tlb[NCPU];
    Th t[NT];
    uint8_t zero, stale, shared;
};

__host__ __device__ static inline int vcpu_vm(int t) { return t < 2 ? 0 : t - 1; }
__host__ __device__ static inline bool veq(Vm a, Vm b) { return a.g == b.g && a.i == b.i; }
__host__ __device__ static inline bool vzero(Vm a) { return a.g == 0 && a.i == 0; }
__host__ __device__ static inline uint16_t bit(int i, int vm) { return (uint16_t)(1u << (i * NVM + vm)); }

// ---- Packed layout: LSB first, as `pack` in vmid.rs ----

__host__ __device__ static inline uint64_t gb(const uint64_t* w, uint32_t off, uint32_t n) {
    uint32_t k = off >> 6, o = off & 63;
    uint64_t v = w[k] >> o;
    if (o + n > 64) v |= w[k + 1] << (64 - o);
    return v & ((1ull << n) - 1);
}
__host__ __device__ static inline void pb(uint64_t* w, uint32_t off, uint32_t n, uint64_t v) {
    uint32_t k = off >> 6, o = off & 63;
    w[k] |= v << o;
    if (o + n > 64) w[k + 1] |= v >> (64 - o);
}

__host__ __device__ static void pack(const St& s, uint64_t* w, int* bad) {
    w[0] = w[1] = w[2] = w[3] = 0;
    uint32_t o = 0;
#define P(n, val)                                   \
    do {                                            \
        uint64_t x_ = (uint64_t)(val);              \
        if (x_ >= (1ull << (n))) *bad = 1;          \
        pb(w, o, n, x_ & ((1ull << (n)) - 1));      \
        o += n;                                     \
    } while (0)
#define PV(v)        \
    do {             \
        P(4, (v).g); \
        P(2, (v).i); \
    } while (0)
    P(4, s.gen);
    for (int k = 0; k < NVM; k++) PV(s.id[k]);
    for (int c = 0; c < NCPU; c++) PV(s.active[c]);
    for (int c = 0; c < NCPU; c++) PV(s.reserved[c]);
    for (int c = 0; c < NCPU; c++) PV(s.vttbr[c]);
    P(4, s.map);
    P(2, s.cur);
    P(1, s.lock);
    for (int c = 0; c < NCPU; c++) P(16, s.tlb[c]);
    for (int t = 0; t < NT; t++) {
        P(2, s.t[t].cpu);
        P(5, s.t[t].pc);
        P(1, s.t[t].upd);
        PV(s.t[t].v);
        PV(s.t[t].old);
    }
    P(1, s.zero);
    P(1, s.stale);
    P(1, s.shared);
#undef P
#undef PV
}

__host__ __device__ static void unpack(const uint64_t* w, St& s) {
    uint32_t o = 0;
#define G(n) (o += n, (uint8_t)gb(w, o - n, n))
#define GV(v)          \
    do {               \
        (v).g = G(4);  \
        (v).i = G(2);  \
    } while (0)
    s.gen = G(4);
    for (int k = 0; k < NVM; k++) GV(s.id[k]);
    for (int c = 0; c < NCPU; c++) GV(s.active[c]);
    for (int c = 0; c < NCPU; c++) GV(s.reserved[c]);
    for (int c = 0; c < NCPU; c++) GV(s.vttbr[c]);
    s.map = G(4);
    s.cur = G(2);
    s.lock = G(1);
    for (int c = 0; c < NCPU; c++) {
        s.tlb[c] = (uint16_t)gb(w, o, 16);
        o += 16;
    }
    for (int t = 0; t < NT; t++) {
        s.t[t].cpu = G(2);
        s.t[t].pc = G(5);
        s.t[t].upd = G(1);
        GV(s.t[t].v);
        GV(s.t[t].old);
    }
    s.zero = G(1);
    s.stale = G(1);
    s.shared = G(1);
#undef G
#undef GV
}

// ---- Properties ----

__host__ __device__ static bool inv(const St& s, int prop) {
    if (prop == 0) return !s.zero && !s.stale;
    if (prop == 2) return !s.shared;
    for (int a = 0; a < NVM; a++)
        for (int b = 0; b < a; b++)
            if (veq(s.id[a], s.id[b]) && s.id[a].g == s.gen) return false;
    return true;
}

// ---- Step, as Model::step in vmid.rs (without canon) ----

__host__ __device__ static void run_guest(St& s, int t) {
    int c = s.t[t].cpu - 1, vm = vcpu_vm(t);
    int i = s.vttbr[c].i;
    if (i == 0) s.zero = 1;
    for (int b = 0; b < NVM; b++)
        if (b != vm && (s.tlb[c] & bit(i, b))) s.stale = 1;
    s.tlb[c] |= bit(i, vm);
}

__host__ __device__ static void check_shared(St& s, int t) {
    int c = s.t[t].cpu - 1, vm = vcpu_vm(t);
    for (int u = 0; u < NT; u++)
        if (u != t && s.t[u].pc == GUEST && vcpu_vm(u) != vm && s.vttbr[s.t[u].cpu - 1].i == s.vttbr[c].i) s.shared = 1;
}

__host__ __device__ static bool alloc_from(St& s, int vm, int from, Vm* nv) {
    for (int i = from; i < NIDX; i++) {
        if (!(s.map & (1u << i))) {
            s.map |= (uint8_t)(1u << i);
            s.cur = (uint8_t)i;
            Vm v = {s.gen, (uint8_t)i};
            s.id[vm] = v;
            *nv = v;
            return true;
        }
    }
    return false;
}

__host__ __device__ static bool step(const St& s0, int cmd, VmParams p, St& s) {
    s = s0;
    int t = cmd / PER_T, j = cmd % PER_T;
    int vm = vcpu_vm(t);
    Vm Z = {0, 0}, INVALID = {1, 0};
    if (j <= 1) {  // SchedIn(t, j)
        int c = j;
        if (s.t[t].pc != OFF) return false;
        for (int u = 0; u < NT; u++)
            if (s.t[u].cpu == c + 1) return false;
        s.t[t].cpu = (uint8_t)(c + 1);
        if (p.fixed) {
            s.t[t].pc = READID;
        } else {
            s.vttbr[c] = s.id[vm];
            s.t[t].pc = LOADED;
        }
        return true;
    }
    if (j == 2) {  // Preempt(t)
        if (s.t[t].pc != LOADED) return false;
        s.active[s.t[t].cpu - 1] = INVALID;
        Th off = {0, OFF, 0, Z, Z};
        s.t[t] = off;
        return true;
    }
    if (j == 4) {  // Fill(t)
        if (s.t[t].pc != GUEST) return false;
        run_guest(s, t);
        return true;
    }
    if (j >= 5) {  // Flush(t, k)
        int k = j - 5;
        int pc = s.t[t].pc;
        if (pc < ROLLFLUSH0 || pc > ROLLFLUSH3) return false;
        int m = pc - ROLLFLUSH0;
        if (m & (1 << k)) return false;
        int done = m | (1 << k);
        Vm x = s.active[k];
        s.active[k] = Z;
        if (vzero(x) && p.keep_reserved) x = s.reserved[k];
        s.map |= (uint8_t)(1u << x.i);
        s.reserved[k] = x;
        s.t[t].pc = done == (1 << NCPU) - 1 ? ROLLTLBI : (uint8_t)(ROLLFLUSH0 + done);
        return true;
    }
    // Next(t)
    if (s.t[t].cpu == 0) return false;
    int c = s.t[t].cpu - 1;
    Th th = s.t[t];
    switch (th.pc) {
        case OFF:
            return false;
        case LOADED:
            if (p.fixed) {
                s.t[t].pc = GUEST;
                check_shared(s, t);
                run_guest(s, t);
            } else {
                s.t[t].pc = READID;
            }
            return true;
        case READID:
            s.t[t].v = s.id[vm];
            s.t[t].upd = 0;
            s.t[t].pc = READACTIVE;
            return true;
        case READACTIVE:
            s.t[t].old = s.active[c];
            s.t[t].pc = CHECK;
            return true;
        case CHECK: {
            bool ok_old = !p.check_old_nonzero || !vzero(th.old);
            s.t[t].pc = (ok_old && th.v.g == s.gen) ? CMPXCHG : LOCK;
            return true;
        }
        case CMPXCHG: {
            Vm prev = s.active[c];
            if (veq(prev, th.old)) s.active[c] = th.v;
            s.t[t].pc = !vzero(prev) ? LOADVTTBR : LOCK;
            return true;
        }
        case LOCK:
            if (s.lock) return false;
            s.lock = 1;
            s.t[t].pc = REREAD;
            return true;
        case REREAD:
            s.t[t].v = s.id[vm];
            s.t[t].pc = s.id[vm].g == s.gen ? SETACTIVE : NEWVMID;
            return true;
        case NEWVMID: {
            s.t[t].upd = 1;
            Vm v = s.id[vm];
            if (!vzero(v)) {
                Vm nv = {s.gen, v.i};
                bool hit = false;
                for (int k = 0; k < NCPU; k++)
                    if (veq(s.reserved[k], v)) {
                        hit = true;
                        s.reserved[k] = nv;
                    }
                if (hit || !(s.map & (1u << v.i))) {
                    s.map |= (uint8_t)(1u << v.i);
                    s.id[vm] = nv;
                    s.t[t].v = nv;
                    s.t[t].pc = SETACTIVE;
                    return true;
                }
            }
            Vm nv;
            if (alloc_from(s, vm, s.cur, &nv)) {
                s.t[t].v = nv;
                s.t[t].pc = SETACTIVE;
            } else {
                s.t[t].pc = ROLLGEN;
            }
            return true;
        }
        case ROLLGEN:
            s.gen = 255;
            s.map = 0;
            s.t[t].pc = ROLLFLUSH0;
            return true;
        case ROLLTLBI: {
            if (p.tlbi)
                for (int k = 0; k < NCPU; k++) s.tlb[k] = 0;
            Vm nv;
            alloc_from(s, vm, 1, &nv);  // always succeeds: more indexes than CPUs
            s.t[t].v = nv;
            s.t[t].pc = SETACTIVE;
            return true;
        }
        case SETACTIVE:
            s.active[c] = th.v;
            s.lock = 0;
            s.t[t].pc = LOADVTTBR;
            return true;
        case LOADVTTBR:
            if (p.fixed || th.upd) s.vttbr[c] = s.id[vm];
            if (p.fixed) {
                s.t[t].pc = LOADED;
            } else {
                s.t[t].pc = GUEST;
                check_shared(s, t);
                run_guest(s, t);
            }
            return true;
        case GUEST:
            s.t[t].pc = LOADED;
            return true;
        default:  // ROLLFLUSH*: see Flush
            return false;
    }
}

// ---- Canonical form, as canon in vmid.rs: dead values reset, then the smallest packed form
// over the 6 orders of VMs 1..3 and the 2 orders of the CPUs, generations renamed in each ----

__host__ __device__ static void dead(St& s) {
    Vm Z = {0, 0};
    for (int t = 0; t < NT; t++) {
        int pc = s.t[t].pc;
        if (!(pc == READACTIVE || pc == CHECK || pc == CMPXCHG || pc == SETACTIVE)) s.t[t].v = Z;
        if (!(pc == CHECK || pc == CMPXCHG)) s.t[t].old = Z;
        if (!(pc == NEWVMID || pc == ROLLGEN || (pc >= ROLLFLUSH0 && pc <= ROLLFLUSH3) || pc == ROLLTLBI ||
              pc == SETACTIVE || pc == LOADVTTBR))
            s.t[t].upd = 0;
    }
    for (int c = 0; c < NCPU; c++) {
        bool used = false;
        for (int t = 0; t < NT; t++)
            if (s.t[t].cpu == c + 1) used = true;
        if (!used) s.vttbr[c] = Z;
    }
}

__host__ __device__ static void permute(const St& s, const uint8_t* pm, int swap, St& r) {
#define VMAP(v) ((v) == 0 ? 0 : pm[(v) - 1])
#define CMAP(c) (swap ? NCPU - 1 - (c) : (c))
    r = s;
    for (int v = 0; v < NVM; v++) r.id[VMAP(v)] = s.id[v];
    for (int c = 0; c < NCPU; c++) {
        r.active[CMAP(c)] = s.active[c];
        r.reserved[CMAP(c)] = s.reserved[c];
        r.vttbr[CMAP(c)] = s.vttbr[c];
        uint16_t x = 0;
        for (int i = 0; i < NIDX; i++)
            for (int v = 0; v < NVM; v++)
                if (s.tlb[c] & bit(i, v)) x |= bit(i, VMAP(v));
        r.tlb[CMAP(c)] = x;
    }
    for (int t = 0; t < NT; t++) {
        int nt = t < 2 ? t : VMAP(vcpu_vm(t)) + 1;
        Th x = s.t[t];
        if (x.cpu) x.cpu = (uint8_t)(CMAP(x.cpu - 1) + 1);
        if (x.pc >= ROLLFLUSH0 && x.pc <= ROLLFLUSH3) {
            int m = x.pc - ROLLFLUSH0, nm = 0;
            for (int k = 0; k < NCPU; k++)
                if (m & (1 << k)) nm |= 1 << CMAP(k);
            x.pc = (uint8_t)(ROLLFLUSH0 + nm);
        }
        r.t[nt] = x;
    }
#undef VMAP
#undef CMAP
}

// Labels are at most 15 after canon; 255 is a rollover's fresh label.
__host__ __device__ static inline void ren(uint8_t* g, uint8_t* map, uint8_t* next) {
    int k = *g == 255 ? 16 : (*g > 16 ? 16 : *g);
    if (map[k] == 0xFF) map[k] = (*next)++;
    *g = map[k];
}

__host__ __device__ static void canon_gen(St& s) {
    uint8_t map[17], next = 2;
    for (int k = 0; k < 17; k++) map[k] = 0xFF;
    map[0] = 0;
    map[1] = 1;
    ren(&s.gen, map, &next);
    for (int k = 0; k < NVM; k++) ren(&s.id[k].g, map, &next);
    for (int c = 0; c < NCPU; c++) ren(&s.active[c].g, map, &next);
    for (int c = 0; c < NCPU; c++) ren(&s.reserved[c].g, map, &next);
    for (int c = 0; c < NCPU; c++) ren(&s.vttbr[c].g, map, &next);
    for (int t = 0; t < NT; t++) {
        ren(&s.t[t].v.g, map, &next);
        ren(&s.t[t].old.g, map, &next);
    }
}

__host__ __device__ static inline bool less4(const uint64_t* a, const uint64_t* b) {
    for (int k = 3; k >= 0; k--)
        if (a[k] != b[k]) return a[k] < b[k];
    return false;
}

__host__ __device__ static void canon(St s, uint64_t* best, int* bad, int sym) {
    const uint8_t perms[6][3] = {{1, 2, 3}, {1, 3, 2}, {2, 1, 3}, {2, 3, 1}, {3, 1, 2}, {3, 2, 1}};
    dead(s);
    bool first = true;
    for (int q = 0; q < (sym ? 6 : 1); q++)
        for (int sw = 0; sw < (sym ? 2 : 1); sw++) {
            St r;
            permute(s, perms[q], sw, r);
            canon_gen(r);
            uint64_t w[4];
            pack(r, w, bad);
            if (first || less4(w, best)) {
                for (int k = 0; k < 4; k++) best[k] = w[k];
                first = false;
            }
        }
}

// ---- Search ----

#define EMPTY 0xFFFFFFFFFFFFFFFFull
#define BUSY 0xFFFFFFFEu
#define DEAD 0xFFFFFFFDu

__host__ __device__ static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ull;
    return x ^ (x >> 33);
}
__host__ __device__ static inline uint64_t hash4(const uint64_t* w) {
    return mix64(w[0] ^ mix64(w[1] ^ mix64(w[2] ^ mix64(w[3] + 0x9e3779b97f4a7c15ull))));
}

// 1 = inserted at *out, 0 = already there, -1 = no room.
__device__ static int ht_insert(unsigned long long* table, uint64_t mask, uint64_t* all, const uint64_t* key,
                                unsigned int* ctr, unsigned int cap, unsigned int* out) {
    uint64_t h = hash4(key);
    unsigned long long fp = (h >> 33) & 0x7FFFFFFFull;
    uint64_t pos = h & mask;
    volatile unsigned long long* vt = table;
    volatile uint64_t* va = all;
    for (uint64_t n = 0; n <= mask; n++) {
        unsigned long long e = vt[pos];
        if (e == EMPTY) {
            unsigned long long old = atomicCAS(&table[pos], EMPTY, (fp << 32) | BUSY);
            if (old == EMPTY) {
                unsigned int k = atomicAdd(&ctr[0], 1u);
                if (k >= cap) {
                    ctr[1] = 1u;
                    atomicExch(&table[pos], (fp << 32) | DEAD);
                    return -1;
                }
                for (int w = 0; w < 4; w++) va[(uint64_t)k * 4 + w] = key[w];
                __threadfence();
                atomicExch(&table[pos], (fp << 32) | k);
                *out = k;
                return 1;
            }
            e = old;
        }
        if ((e >> 32) == fp) {
            while ((unsigned int)e == BUSY) e = vt[pos];
            unsigned int idx = (unsigned int)e;
            if (idx == DEAD) return -1;
            bool same = true;
            for (int w = 0; w < 4; w++)
                if (va[(uint64_t)idx * 4 + w] != key[w]) same = false;
            if (same) return 0;
        }
        pos = (pos + 1) & mask;
    }
    ctr[1] = 1u;
    return -1;
}

// ctr: 0 count, 1 capacity reached, 2 first broken state, 3 a label does not fit.
// big: 0 steps into broken states, 1 broken states.
__global__ void k_level(uint64_t* all, uint32_t* parent, uint8_t* pcmd, unsigned long long* table, uint64_t mask,
                        uint32_t lo, uint32_t hi, VmParams p, unsigned int* ctr, unsigned long long* big,
                        unsigned int cap) {
    uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (g >= (uint64_t)(hi - lo) * NCMD) return;
    uint32_t i = lo + (uint32_t)(g / NCMD);
    int c = (int)(g % NCMD);
    St s, t;
    unpack(all + (uint64_t)i * 4, s);
    if (!inv(s, p.prop)) return;
    if (!step(s, c, p, t)) return;
    uint64_t key[4];
    int bad = 0;
    canon(t, key, &bad, p.sym);
    if (bad) {
        ctr[3] = 1u;
        return;
    }
    bool broken = !inv(t, p.prop);
    if (broken) atomicAdd(&big[0], 1ull);
    unsigned int k;
    int r = ht_insert(table, mask, all, key, ctr, cap, &k);
    if (r == 1) {
        parent[k] = i;
        pcmd[k] = (uint8_t)c;
        if (broken) {
            atomicAdd(&big[1], 1ull);
            atomicMin(&ctr[2], k);
        }
    }
}

__global__ void k_step(const uint64_t* in, uint32_t n, int cmd, VmParams p, uint64_t* out, uint8_t* en) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    St s, t;
    unpack(in + (uint64_t)i * 4, s);
    int bad = 0;
    if (step(s, cmd, p, t)) {
        canon(t, out + (uint64_t)i * 4, &bad, p.sym);
        en[i] = bad ? 2 : 1;
    } else {
        en[i] = 0;
    }
}

#define CK(x)                                   \
    do {                                        \
        cudaError_t e_ = (x);                   \
        if (e_ != cudaSuccess) return -(int)e_; \
    } while (0)

static struct {
    uint64_t* all;
    uint32_t* parent;
    uint8_t* cmd;
    unsigned long long *table, *big;
    unsigned int* ctr;
    unsigned long long n;
} V;

extern "C" void vm_gpu_free(void) {
    cudaFree(V.all);
    cudaFree(V.parent);
    cudaFree(V.cmd);
    cudaFree(V.table);
    cudaFree(V.big);
    cudaFree(V.ctr);
    memset(&V, 0, sizeof V);
}

extern "C" int vm_gpu_explore(VmParams p, unsigned int cap, VmResult* res) {
    vm_gpu_free();
    unsigned long long size = 1;
    while (size < 2ull * cap) size <<= 1;
    CK(cudaMalloc(&V.all, (size_t)cap * 32));
    CK(cudaMalloc(&V.parent, (size_t)cap * 4));
    CK(cudaMalloc(&V.cmd, (size_t)cap));
    CK(cudaMalloc(&V.table, (size_t)size * 8));
    CK(cudaMalloc(&V.big, 2 * sizeof(unsigned long long)));
    CK(cudaMalloc(&V.ctr, 4 * sizeof(unsigned int)));
    CK(cudaMemset(V.table, 0xFF, (size_t)size * 8));
    CK(cudaMemset(V.big, 0, 2 * sizeof(unsigned long long)));
    // The start state: gen 1, cur_idx 1, everything else 0.
    St s0;
    memset(&s0, 0, sizeof s0);
    s0.gen = 1;
    s0.cur = 1;
    uint64_t w[4];
    int bad = 0;
    pack(s0, w, &bad);
    CK(cudaMemcpy(V.all, w, 32, cudaMemcpyHostToDevice));
    uint64_t h = hash4(w);
    unsigned long long e = (((h >> 33) & 0x7FFFFFFFull) << 32) | 0ull;
    CK(cudaMemcpy(V.table + (h & (size - 1)), &e, 8, cudaMemcpyHostToDevice));
    unsigned int ctr[4] = {1u, 0u, 0xFFFFFFFFu, 0u};
    CK(cudaMemcpy(V.ctr, ctr, sizeof ctr, cudaMemcpyHostToDevice));
    uint32_t lo = 0, hi = 1, levels = 0;
    while (lo < hi) {
        uint64_t n = (uint64_t)(hi - lo) * NCMD;
        unsigned int threads = 256;
        unsigned int blocks = (unsigned int)((n + threads - 1) / threads);
        k_level<<<blocks, threads>>>(V.all, V.parent, V.cmd, V.table, size - 1, lo, hi, p, V.ctr, V.big, cap);
        CK(cudaGetLastError());
        CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(ctr, V.ctr, sizeof ctr, cudaMemcpyDeviceToHost));
        levels++;
        if (ctr[1] || ctr[3]) break;
        lo = hi;
        hi = ctr[0] < cap ? ctr[0] : cap;
    }
    unsigned long long big[2];
    CK(cudaMemcpy(big, V.big, sizeof big, cudaMemcpyDeviceToHost));
    res->states = ctr[0] < cap ? ctr[0] : cap;
    res->levels = levels;
    res->violation = ctr[2];
    res->breaks = big[0];
    res->broken = big[1];
    res->status = ctr[3] ? 3 : (ctr[1] ? 2 : 0);
    V.n = res->states;
    return 0;
}

extern "C" int vm_gpu_fetch(uint64_t* all, uint32_t* parent, uint8_t* cmd) {
    if (all) CK(cudaMemcpy(all, V.all, V.n * 32, cudaMemcpyDeviceToHost));
    if (parent) CK(cudaMemcpy(parent, V.parent, V.n * 4, cudaMemcpyDeviceToHost));
    if (cmd) CK(cudaMemcpy(cmd, V.cmd, V.n, cudaMemcpyDeviceToHost));
    return 0;
}

extern "C" int vm_gpu_step(VmParams p, const uint64_t* states, unsigned int n, int cmd, uint64_t* out,
                           uint8_t* en) {
    uint64_t *din, *dout;
    uint8_t* den;
    CK(cudaMalloc(&din, (size_t)n * 32));
    CK(cudaMalloc(&dout, (size_t)n * 32));
    CK(cudaMalloc(&den, n));
    CK(cudaMemcpy(din, states, (size_t)n * 32, cudaMemcpyHostToDevice));
    k_step<<<(n + 255) / 256, 256>>>(din, n, cmd, p, dout, den);
    CK(cudaGetLastError());
    CK(cudaMemcpy(out, dout, (size_t)n * 32, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(en, den, n, cudaMemcpyDeviceToHost));
    cudaFree(din);
    cudaFree(dout);
    cudaFree(den);
    return 0;
}
