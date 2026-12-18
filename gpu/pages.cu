// GPU search for the packed page model.
//
// pc_step and pc_inv must match step and invariant in src/packed.rs. Every GPU result is
// checked on the CPU, so a difference between the two is caught.
//
// The search keeps everything on the card: a bit array with one bit per possible state,
// and the list of states found, with how each was reached. Each level of the search runs
// one kernel per command over the whole frontier.

#include <cuda_runtime.h>
#include <stdint.h>
#include <string.h>

extern "C" {
struct PcParams {
    int pods, slots, pages, vbits, wipe, check_all, sym, scrub, prop, vcanon;
};
struct PcResult {
    unsigned long long states;
    unsigned int levels;
    int status;  // 0 complete, 1 property broken, 2 capacity reached
    unsigned int violation;
};
}

__host__ __device__ static inline uint32_t getf(uint32_t s, uint32_t off, uint32_t n) {
    return (s >> off) & ((1u << n) - 1u);
}

__host__ __device__ static inline uint32_t putf(uint32_t s, uint32_t off, uint32_t n, uint32_t v) {
    uint32_t m = ((1u << n) - 1u) << off;
    return (s & ~m) | ((v << off) & m);
}

__host__ __device__ static bool pc_step(uint32_t s, uint32_t cmd, PcParams p, uint32_t* out) {
    uint32_t per = 2u + (1u << p.vbits);
    uint32_t f = cmd / per, r = cmd % per;
    uint32_t slots = (uint32_t)p.slots, pod = f / slots;
    uint32_t nf = (uint32_t)(p.pods * p.slots), d = 3u * nf, vb = (uint32_t)p.vbits;
    uint32_t cur = getf(s, 3u * f, 3u);
    if (r == 0) {
        if (cur != 0) return false;
        for (uint32_t m = 0; m < (uint32_t)p.pages; m++) {
            bool used = false;
            for (uint32_t g = 0; g < nf; g++) {
                if ((p.check_all || g / slots == pod) && getf(s, 3u * g, 3u) == m + 1u) used = true;
            }
            if (!used) {
                uint32_t t = putf(s, 3u * f, 3u, m + 1u);
                if (p.wipe) t = putf(t, d + m * vb, vb, 0u);
                *out = t;
                return true;
            }
        }
        return false;
    }
    if (cur == 0) return false;
    if (r == 1) {
        uint32_t t = putf(s, 3u * f, 3u, 0u);
        if (p.scrub) t = putf(t, d + (cur - 1u) * vb, vb, 0u);
        *out = t;
        return true;
    }
    *out = putf(s, d + (cur - 1u) * vb, vb, r - 2u);
    return true;
}

__host__ __device__ static bool pc_inv(uint32_t s, PcParams p) {
    uint32_t nf = (uint32_t)(p.pods * p.slots);
    if (p.prop & 1) {
        for (uint32_t g = 0; g < nf; g++) {
            uint32_t a = getf(s, 3u * g, 3u);
            if (a == 0) continue;
            for (uint32_t h = g + 1; h < nf; h++)
                if (getf(s, 3u * h, 3u) == a) return false;
        }
    }
    if (p.prop & 2) {
        uint32_t d = 3u * nf, vb = (uint32_t)p.vbits;
        for (uint32_t m = 0; m < (uint32_t)p.pages; m++) {
            bool mapped = false;
            for (uint32_t g = 0; g < nf; g++)
                if (getf(s, 3u * g, 3u) == m + 1u) mapped = true;
            if (!mapped && (vb == 0 || getf(s, d + m * vb, vb) != 0)) return false;
        }
    }
    return true;
}

// ---- Symmetry: the standard form. Must match canon_keys in src/packed.rs. ----
// Sorts the slots of each pod, then the pods except `fixed` (-1 for none), descending.
__host__ __device__ static void canon_keys(uint32_t* k, PcParams p, int fixed) {
    int np = p.pods, ns = p.slots;
    for (int q = 0; q < np; q++)
        for (int i = 1; i < ns; i++)
            for (int j = i; j > 0 && k[q * ns + j] > k[q * ns + j - 1]; j--) {
                uint32_t x = k[q * ns + j];
                k[q * ns + j] = k[q * ns + j - 1];
                k[q * ns + j - 1] = x;
            }
    int mv[3], n = 0;
    for (int q = 0; q < np; q++)
        if (q != fixed) mv[n++] = q;
    for (int a = 1; a < n; a++)
        for (int b = a; b > 0; b--) {
            int x = mv[b], y = mv[b - 1];
            bool greater = false;
            for (int j = 0; j < ns; j++) {
                if (k[x * ns + j] != k[y * ns + j]) {
                    greater = k[x * ns + j] > k[y * ns + j];
                    break;
                }
            }
            if (!greater) break;
            for (int j = 0; j < ns; j++) {
                uint32_t t = k[x * ns + j];
                k[x * ns + j] = k[y * ns + j];
                k[y * ns + j] = t;
            }
        }
}

__host__ __device__ static uint32_t pc_canon(uint32_t s, PcParams p) {
    uint32_t k[9];
    int nf = p.pods * p.slots;
    for (int i = 0; i < nf; i++) k[i] = getf(s, 3u * i, 3u);
    canon_keys(k, p, -1);
    for (int i = 0; i < nf; i++) s = putf(s, 3u * i, 3u, k[i]);
    return s;
}

__host__ __device__ static void pc_canon_pair(uint32_t* s, uint32_t* t, uint32_t u, PcParams p) {
    uint32_t k[9];
    int nf = p.pods * p.slots;
    for (int i = 0; i < nf; i++) k[i] = getf(*s, 3u * i, 3u) << 3 | getf(*t, 3u * i, 3u);
    canon_keys(k, p, (int)u);
    for (int i = 0; i < nf; i++) {
        *s = putf(*s, 3u * i, 3u, k[i] >> 3);
        *t = putf(*t, 3u * i, 3u, k[i] & 7u);
    }
}

// Value patterns: rename values in order of first appearance. Must match canon_values in Rust.
__host__ __device__ static void pc_canon_values(uint32_t* s, uint32_t* t, PcParams p) {
    uint32_t vb = (uint32_t)p.vbits, d = 3u * (uint32_t)(p.pods * p.slots);
    uint32_t map[16];
    for (int i = 0; i < 16; i++) map[i] = 0;
    uint32_t next = 1;
    uint32_t* st[2] = {s, t};
    for (int r = 0; r < 2; r++)
        for (uint32_t m = 0; m < (uint32_t)p.pages; m++) {
            uint32_t v = getf(*st[r], d + m * vb, vb);
            if (v != 0) {
                if (map[v] == 0) map[v] = next++;
                *st[r] = putf(*st[r], d + m * vb, vb, map[v]);
            }
        }
}

__global__ void k_expand(uint32_t* all, uint32_t* parent, uint16_t* pcmd, unsigned long long* bitmap,
                         uint32_t lo, uint32_t hi, uint32_t cmd, PcParams p, unsigned int* ctr,
                         unsigned int cap) {
    // ctr[0] = count, ctr[1] = capacity reached, ctr[2] = first index that breaks the property
    uint32_t i = lo + blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= hi) return;
    uint32_t t;
    if (!pc_step(all[i], cmd, p, &t)) return;
    if (p.sym) t = pc_canon(t, p);
    unsigned long long bit = 1ull << (t & 63u);
    if (atomicOr(&bitmap[t >> 6], bit) & bit) return;
    unsigned int k = atomicAdd(&ctr[0], 1u);
    if (k >= cap) {
        ctr[1] = 1u;
        return;
    }
    all[k] = t;
    parent[k] = i;
    pcmd[k] = (uint16_t)cmd;
    if (!pc_inv(t, p)) atomicMin(&ctr[2], k);
}

// ---- Separation: two runs side by side, packed into 64 bits. Must match src/packed.rs. ----

#define EMPTY 0xFFFFFFFFFFFFFFFFull

__host__ __device__ static inline unsigned long long mix64(unsigned long long x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ull;
    return x ^ (x >> 33);
}

// Does pod u see the same in s and t? Per slot: mapped or not, and the content.
__host__ __device__ static bool pc_view_eq(uint32_t s, uint32_t t, uint32_t u, PcParams p) {
    uint32_t slots = (uint32_t)p.slots, vb = (uint32_t)p.vbits, d = 3u * (uint32_t)(p.pods * p.slots);
    for (uint32_t k = 0; k < slots; k++) {
        uint32_t f = u * slots + k;
        uint32_t a = getf(s, 3u * f, 3u), b = getf(t, 3u * f, 3u);
        uint32_t va = a ? getf(s, d + (a - 1u) * vb, vb) : 0xFFu;
        uint32_t vb2 = b ? getf(t, d + (b - 1u) * vb, vb) : 0xFFu;
        if (va != vb2) return false;
    }
    return true;
}

// 1 = inserted, 0 = already there, -1 = table full.
__device__ static int ht_insert(unsigned long long* table, unsigned long long mask, unsigned long long key) {
    unsigned long long h = mix64(key) & mask;
    for (unsigned long long n = 0; n <= mask; n++) {
        unsigned long long old = atomicCAS(&table[h], EMPTY, key);
        if (old == EMPTY) return 1;
        if (old == key) return 0;
        h = (h + 1) & mask;
    }
    return -1;
}

__global__ void k_pair(unsigned long long* all, uint32_t* parent, uint16_t* pcmd, unsigned long long* table,
                       unsigned long long mask, uint32_t lo, uint32_t hi, uint32_t cmd, int both, uint32_t u,
                       PcParams p, unsigned int* ctr, unsigned int cap) {
    uint32_t i = lo + blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= hi) return;
    unsigned long long key = all[i];
    uint32_t s = (uint32_t)key, t = (uint32_t)(key >> 32), s2 = s, t2 = t;
    bool a = pc_step(s, cmd, p, &s2);
    if (both) {
        bool b = pc_step(t, cmd, p, &t2);
        if (!a && !b) return;
    } else if (!a) {
        return;
    }
    if (p.vcanon) pc_canon_values(&s2, &t2, p);
    if (p.sym) pc_canon_pair(&s2, &t2, u, p);
    unsigned long long k2 = (unsigned long long)s2 | ((unsigned long long)t2 << 32);
    int r = ht_insert(table, mask, k2);
    if (r == 0) return;
    if (r < 0) {
        ctr[1] = 1u;
        return;
    }
    unsigned int k = atomicAdd(&ctr[0], 1u);
    if (k >= cap) {
        ctr[1] = 1u;
        return;
    }
    all[k] = k2;
    parent[k] = i;
    pcmd[k] = (uint16_t)cmd;
    if (!pc_view_eq(s2, t2, u, p)) atomicMin(&ctr[2], k);
}

__global__ void k_step(const uint32_t* in, uint32_t n, uint32_t cmd, PcParams p, uint32_t* out,
                       unsigned char* en) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    uint32_t t = 0;
    en[i] = pc_step(in[i], cmd, p, &t) ? 1 : 0;
    out[i] = t;
}

#define CK(x)                                       \
    do {                                            \
        cudaError_t e_ = (x);                       \
        if (e_ != cudaSuccess) return -(int)e_;     \
    } while (0)

static struct {
    unsigned long long *pairs, *table;
    uint32_t *all, *parent;
    uint16_t* cmd;
    unsigned long long* bitmap;
    unsigned int* ctr;
    unsigned long long n;
} G;

extern "C" void pc_gpu_free(void) {
    cudaFree(G.all);
    cudaFree(G.parent);
    cudaFree(G.cmd);
    cudaFree(G.bitmap);
    cudaFree(G.ctr);
    cudaFree(G.pairs);
    cudaFree(G.table);
    memset(&G, 0, sizeof G);
}

extern "C" int pc_gpu_info(char* name, int len) {
    cudaDeviceProp pr;
    CK(cudaGetDeviceProperties(&pr, 0));
    strncpy(name, pr.name, (size_t)len - 1);
    name[len - 1] = 0;
    return pr.multiProcessorCount;
}

extern "C" int pc_gpu_explore(PcParams p, unsigned int cap, PcResult* res) {
    pc_gpu_free();
    uint32_t nf = (uint32_t)(p.pods * p.slots);
    uint32_t bits = 3u * nf + (uint32_t)(p.pages * p.vbits);
    uint32_t ncmd = nf * (2u + (1u << p.vbits));
    unsigned long long words = bits >= 6 ? (1ull << (bits - 6)) : 1ull;
    CK(cudaMalloc(&G.all, (size_t)cap * 4));
    CK(cudaMalloc(&G.parent, (size_t)cap * 4));
    CK(cudaMalloc(&G.cmd, (size_t)cap * 2));
    CK(cudaMalloc(&G.bitmap, (size_t)words * 8));
    CK(cudaMalloc(&G.ctr, 3 * sizeof(unsigned int)));
    CK(cudaMemset(G.bitmap, 0, (size_t)words * 8));
    uint32_t init = 0;
    unsigned long long first = 1ull;
    unsigned int ctr[3] = {1u, 0u, pc_inv(init, p) ? 0xFFFFFFFFu : 0u};
    CK(cudaMemcpy(G.all, &init, 4, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(G.bitmap, &first, 8, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(G.ctr, ctr, sizeof ctr, cudaMemcpyHostToDevice));
    uint32_t lo = 0, hi = 1, levels = 0;
    while (lo < hi && ctr[2] == 0xFFFFFFFFu) {
        uint32_t n = hi - lo, threads = 256, blocks = (n + threads - 1) / threads;
        for (uint32_t c = 0; c < ncmd; c++)
            k_expand<<<blocks, threads>>>(G.all, G.parent, G.cmd, G.bitmap, lo, hi, c, p, G.ctr, cap);
        CK(cudaGetLastError());
        CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(ctr, G.ctr, sizeof ctr, cudaMemcpyDeviceToHost));
        levels++;
        if (ctr[1]) break;
        lo = hi;
        hi = ctr[0] < cap ? ctr[0] : cap;
    }
    res->states = ctr[0] < cap ? ctr[0] : cap;
    res->levels = levels;
    res->violation = ctr[2];
    res->status = ctr[2] != 0xFFFFFFFFu ? 1 : (ctr[1] ? 2 : 0);
    G.n = res->states;
    return 0;
}

extern "C" int pc_gpu_fetch(uint32_t* all, uint32_t* parent, uint16_t* cmd) {
    if (all) CK(cudaMemcpy(all, G.all, G.n * 4, cudaMemcpyDeviceToHost));
    if (parent) CK(cudaMemcpy(parent, G.parent, G.n * 4, cudaMemcpyDeviceToHost));
    if (cmd) CK(cudaMemcpy(cmd, G.cmd, G.n * 2, cudaMemcpyDeviceToHost));
    return 0;
}

extern "C" int pc_gpu_step(PcParams p, const uint32_t* states, unsigned int n, unsigned int cmd,
                           uint32_t* out, unsigned char* en) {
    uint32_t *din, *dout;
    unsigned char* den;
    CK(cudaMalloc(&din, (size_t)n * 4));
    CK(cudaMalloc(&dout, (size_t)n * 4));
    CK(cudaMalloc(&den, n));
    CK(cudaMemcpy(din, states, (size_t)n * 4, cudaMemcpyHostToDevice));
    k_step<<<(n + 255) / 256, 256>>>(din, n, cmd, p, dout, den);
    CK(cudaGetLastError());
    CK(cudaMemcpy(out, dout, (size_t)n * 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(en, den, n, cudaMemcpyDeviceToHost));
    cudaFree(din);
    cudaFree(dout);
    cudaFree(den);
    return 0;
}

extern "C" int pc_gpu_separation(PcParams p, unsigned int u, unsigned int cap, PcResult* res) {
    pc_gpu_free();
    uint32_t per = 2u + (1u << p.vbits);
    uint32_t ncmd = (uint32_t)(p.pods * p.slots) * per;
    unsigned long long size = 1;
    while (size < 2ull * cap) size <<= 1;
    CK(cudaMalloc(&G.pairs, (size_t)cap * 8));
    CK(cudaMalloc(&G.parent, (size_t)cap * 4));
    CK(cudaMalloc(&G.cmd, (size_t)cap * 2));
    CK(cudaMalloc(&G.table, (size_t)size * 8));
    CK(cudaMalloc(&G.ctr, 3 * sizeof(unsigned int)));
    CK(cudaMemset(G.table, 0xFF, (size_t)size * 8));
    unsigned long long start = 0ull;
    unsigned int ctr[3] = {1u, 0u, 0xFFFFFFFFu};
    CK(cudaMemcpy(G.pairs, &start, 8, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(G.ctr, ctr, sizeof ctr, cudaMemcpyHostToDevice));
    // Put the start pair into the table: its hash slot is computed on the host.
    unsigned long long h = mix64(start) & (size - 1);
    CK(cudaMemcpy(G.table + h, &start, 8, cudaMemcpyHostToDevice));
    uint32_t lo = 0, hi = 1, levels = 0;
    while (lo < hi && ctr[2] == 0xFFFFFFFFu) {
        uint32_t n = hi - lo, threads = 256, blocks = (n + threads - 1) / threads;
        for (uint32_t c = 0; c < ncmd; c++) {
            int both = (c / per) / (uint32_t)p.slots == u;
            k_pair<<<blocks, threads>>>(G.pairs, G.parent, G.cmd, G.table, size - 1, lo, hi, c, both, u, p, G.ctr, cap);
        }
        CK(cudaGetLastError());
        CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(ctr, G.ctr, sizeof ctr, cudaMemcpyDeviceToHost));
        levels++;
        if (ctr[1]) break;
        lo = hi;
        hi = ctr[0] < cap ? ctr[0] : cap;
    }
    res->states = ctr[0] < cap ? ctr[0] : cap;
    res->levels = levels;
    res->violation = ctr[2];
    res->status = ctr[2] != 0xFFFFFFFFu ? 1 : (ctr[1] ? 2 : 0);
    G.n = res->states;
    return 0;
}

extern "C" int pc_gpu_fetch_pairs(unsigned long long* pairs, uint32_t* parent, uint16_t* cmd) {
    if (pairs) CK(cudaMemcpy(pairs, G.pairs, G.n * 8, cudaMemcpyDeviceToHost));
    if (parent) CK(cudaMemcpy(parent, G.parent, G.n * 4, cudaMemcpyDeviceToHost));
    if (cmd) CK(cudaMemcpy(cmd, G.cmd, G.n * 2, cudaMemcpyDeviceToHost));
    return 0;
}
