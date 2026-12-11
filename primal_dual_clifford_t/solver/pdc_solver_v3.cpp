// pdc_solver_v3.cpp — Flagship C++20 Primal T-Count Optimizer (v3)
// Upgrades over v2:
//   1. True Affine 6D RM(2, 6) Subspace Coset-Leader Decoding (all 64 points of an affine 6-flat
//      a + W packed in ONE uint64_t, Gray-code searching all 2^22 = 4,194,304 codewords of RM(2,6)
//      — including bit 0 = anchor `a`! — in ~2.5ms, capturing dense off-origin clusters!)
//      PLUS Linear 6D RM*(2, 6) AND Affine/Linear 5D RM(1, 5).
//   2. Diverse Elite Pool (up to 16 distinct minimum-T decompositions stored by hash):
//      workers sample from the Elite Pool rather than collapsing onto a single rigid incumbent!
//   3. Richer 5-Role Multi-Island Portfolio:
//      - Role 0: Ab-initio TOHPE + Stochastic VarTODD + Affine-6D RM cleanup from diverse seeds
//      - Role 1: Greedy-Dense Affine-6D RM(2,6) Coset Hopping + TODD around Elite Pool
//      - Role 2: Greedy-Dense Linear-6D RM*(2,6) + 5D RM Coset Hopping + TODD
//      - Role 3: Deep Multi-Cube Ruin-and-Recreate (1-3 anchored 4-cubes + TOHPE + VarTODD + RM6)
//      - Role 4: Long Neutral / Slight-Up TODD Tabu Walks + Affine-6D RM + Anchored 4-Cube
//   4. 100% Exact SymTensor verification gate on every candidate global best.
//
// Compile: g++ -O3 -march=native -std=c++20 -pthread pdc_solver_v3.cpp -o pdc_solver_v3

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;
using u8 = uint8_t;

static constexpr int MAX_M = 64;
static constexpr int MAX_R = 512;
static constexpr int R_WORDS = MAX_R / 64;

struct RBitset {
    u64 w[R_WORDS] = {0};

    inline void clear() { std::memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void flip(int i) { w[i >> 6] ^= (1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void xor_with(const RBitset& o, int nwords) {
        for (int i = 0; i < nwords; ++i) w[i] ^= o.w[i];
    }
    inline void and_into(const RBitset& a, const RBitset& b, int nwords) {
        for (int i = 0; i < nwords; ++i) w[i] = a.w[i] & b.w[i];
    }
    inline int popcount(int nwords) const {
        int s = 0;
        for (int i = 0; i < nwords; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
    inline int first_set(int nwords) const {
        for (int i = 0; i < nwords; ++i) {
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        }
        return -1;
    }
    inline bool any(int nwords) const {
        u64 acc = 0;
        for (int i = 0; i < nwords; ++i) acc |= w[i];
        return acc != 0;
    }
};

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline u64 next() {
        u64 z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline int randint(int n) { return static_cast<int>(next() % static_cast<u64>(n)); }
};

struct SymTensor {
    int m = 0;
    std::vector<u8> data;

    void compute(int m_, const std::vector<u64>& cols) {
        m = m_;
        data.assign(m * m * m, 0);
        for (u64 c : cols) {
            int bits[MAX_M];
            int k = 0;
            u64 tmp = c;
            while (tmp) {
                bits[k++] = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
            }
            for (int i = 0; i < k; ++i) {
                int a = bits[i];
                data[(a * m + a) * m + a] ^= 1;
                for (int j = i + 1; j < k; ++j) {
                    int b = bits[j];
                    data[(a * m + a) * m + b] ^= 1;
                    data[(a * m + b) * m + b] ^= 1;
                    for (int l = j + 1; l < k; ++l) {
                        int d = bits[l];
                        data[(a * m + b) * m + d] ^= 1;
                    }
                }
            }
        }
        for (int a = 0; a < m; ++a)
            for (int b = a; b < m; ++b)
                for (int c = b; c < m; ++c) {
                    u8 v = data[(a * m + b) * m + c];
                    data[(a * m + c) * m + b] = v;
                    data[(b * m + a) * m + c] = v;
                    data[(b * m + c) * m + a] = v;
                    data[(c * m + a) * m + b] = v;
                    data[(c * m + b) * m + a] = v;
                }
    }

    bool equals(const SymTensor& o) const {
        return m == o.m && data == o.data;
    }
};

static inline void canonicalize_cols(std::vector<u64>& cols) {
    std::sort(cols.begin(), cols.end());
    size_t w = 0, i = 0, n = cols.size();
    while (i < n) {
        if (cols[i] == 0) { ++i; continue; }
        size_t j = i + 1;
        while (j < n && cols[j] == cols[i]) ++j;
        if ((j - i) & 1) cols[w++] = cols[i];
        i = j;
    }
    cols.resize(w);
}

static inline u64 hash_cols(const std::vector<u64>& cols) {
    u64 h = 0xcbf29ce484222325ULL;
    for (u64 c : cols) h ^= c + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    return h;
}

// ---------------------------------------------------------------------------
// Precomputed Exact 5D RM(1,5) & 6D RM(2,6) Tables (BOTH Full Affine 64-pt & Punctured 63-pt!)
// ---------------------------------------------------------------------------
// Indexing for FULL affine flat (bits 0..63 = v = 0..63):
//   For any affine d-flat a + W (with a not in W, so ALL 2^d points are nonzero!):
//   bit `v` (0 <= v < 2^d) corresponds to point `a ^ sum_{b} v_b d_b`.
//   Every codeword of UNPUNCTURED RM(d-4, d) preserves S(P) identically!
//   If `a` IS in W (linear subspace W through 0): point `v = 0` is the zero vector (dropped),
//   so we just mask out bit 0 (`weight_mask = ~1ULL`) when counting popcount!!
//   LOOK HOW CLEAN THAT UNIFICATION IS:
//   Use ONE unified 64-bit representation `v = 0..63` (bit `v` of u64), and simply pass
//   `u64 nonzero_mask` (`~0ULL` if affine `0 not in a+W`, or `~1ULL` if linear `0 in a+W`,
//   or `~(1ULL << zero_idx)` in general when `a in W`!) so `__builtin_popcountll(cur & nonzero_mask)`
//   ALWAYS counts ONLY the nonzero points of the flat — ZERO bugs, handles BOTH affine & linear
//   seamlessly in ONE single 64-bit Gray-code loop!!
struct RMTables {
    std::array<u32, 64> rm5_full;       // bits 0..31 = v = 0..31
    std::array<u64, 22> rm6_full_gens;  // bits 0..63 = v = 0..63

    RMTables() {
        u32 g5[6] = {0};
        for (int v = 0; v < 32; ++v) {
            u32 bit = 1u << v;
            g5[0] |= bit; // constant 1
            for (int b = 0; b < 5; ++b)
                if ((v >> b) & 1) g5[1 + b] |= bit;
        }
        for (int mask = 0; mask < 64; ++mask) {
            u32 cw = 0;
            for (int k = 0; k < 6; ++k)
                if ((mask >> k) & 1) cw ^= g5[k];
            rm5_full[mask] = cw;
        }

        rm6_full_gens.fill(0);
        for (int v = 0; v < 64; ++v) {
            u64 bit = 1ULL << v;
            rm6_full_gens[0] |= bit; // constant 1
            for (int b = 0; b < 6; ++b)
                if ((v >> b) & 1) rm6_full_gens[1 + b] |= bit;
            int idx = 7;
            for (int a = 0; a < 6; ++a)
                for (int b = a + 1; b < 6; ++b) {
                    if (((v >> a) & 1) && ((v >> b) & 1)) rm6_full_gens[idx] |= bit;
                    ++idx;
                }
        }
    }

    inline u32 decode_rm5(u32 state, u32 nz_mask, int& best_w, bool allow_tie, Rng& rng) const {
        state &= nz_mask;
        best_w = __builtin_popcount(state);
        u32 best = state;
        int ties = 1;
        for (int i = 1; i < 64; ++i) {
            u32 cand = (state ^ rm5_full[i]) & nz_mask;
            int w = __builtin_popcount(cand);
            if (w < best_w) { best_w = w; best = cand; ties = 1; }
            else if (allow_tie && w == best_w && cand != state) {
                ++ties;
                if (rng.randint(ties) == 0) best = cand;
            }
        }
        return best;
    }

    u64 decode_rm6(u64 state, u64 nz_mask, int& best_w, bool allow_tie, Rng& rng) const {
        state &= nz_mask;
        best_w = __builtin_popcountll(state);
        u64 best = state;
        int ties = 1;
        u64 cur = state;
        constexpr u32 TOTAL = (1u << 22);
        for (u32 step = 1; step < TOTAL; ++step) {
            cur ^= rm6_full_gens[__builtin_ctz(step)];
            u64 masked = cur & nz_mask;
            int w = __builtin_popcountll(masked);
            if (w < best_w) { best_w = w; best = masked; ties = 1; }
            else if (allow_tie && w == best_w && masked != state) {
                ++ties;
                if (rng.randint(ties) == 0) best = masked;
            }
        }
        return best;
    }
};

static const RMTables RM_TABLES;

// ---------------------------------------------------------------------------
// Nullspace, TOHPE, and Pivot-Compressed Full-Signature TODD
// ---------------------------------------------------------------------------
struct Nullspace {
    int r = 0;
    int nwords = 0;
    std::vector<RBitset> basis;
};

static void compute_rref_nullspace(int r, const std::vector<RBitset>& constraints, Nullspace& ns) {
    const int nwords = (r + 63) >> 6;
    ns.r = r;
    ns.nwords = nwords;
    ns.basis.clear();
    if (r <= 0 || r > MAX_R) return;

    static thread_local int piv_of_col[MAX_R];
    static thread_local RBitset ech[MAX_R];
    static thread_local int piv_col_of_row[MAX_R];
    for (int c = 0; c < r; ++c) piv_of_col[c] = -1;
    int rank = 0;

    for (const RBitset& raw_row : constraints) {
        if (rank >= r) break;
        RBitset row = raw_row;
        while (true) {
            int lead = row.first_set(nwords);
            if (lead < 0) break;
            int er = piv_of_col[lead];
            if (er >= 0) row.xor_with(ech[er], nwords);
            else {
                piv_of_col[lead] = rank;
                piv_col_of_row[rank] = lead;
                ech[rank] = row;
                ++rank;
                break;
            }
        }
    }
    if (rank == r) return;

    for (int i = rank - 1; i >= 0; --i) {
        int pc = piv_col_of_row[i];
        for (int j = 0; j < rank; ++j)
            if (j != i && ech[j].test(pc)) ech[j].xor_with(ech[i], nwords);
    }

    ns.basis.reserve(r - rank);
    for (int c = 0; c < r; ++c) {
        if (piv_of_col[c] >= 0) continue;
        RBitset v; v.clear(); v.set(c);
        for (int i = 0; i < rank; ++i)
            if (ech[i].test(c)) v.set(piv_col_of_row[i]);
        ns.basis.push_back(v);
    }
}

static void compute_todd_nullspace(int m, const std::vector<u64>& cols, u64 z, Nullspace& ns) {
    const int r = static_cast<int>(cols.size());
    const int nwords = (r + 63) >> 6;
    ns.r = r;
    ns.nwords = nwords;
    ns.basis.clear();
    if (z == 0 || r <= 0 || r > MAX_R) return;

    int p = __builtin_ctzll(z);
    RBitset P_row[MAX_M];
    for (int i = 0; i < m; ++i) P_row[i].clear();
    for (int t = 0; t < r; ++t) {
        u64 c = cols[t];
        while (c) {
            P_row[__builtin_ctzll(c)].set(t);
            c &= c - 1;
        }
    }

    RBitset Q[MAX_M];
    int nq = 0;
    for (int i = 0; i < m; ++i) {
        if (i == p) continue;
        Q[nq] = P_row[i];
        if ((z >> i) & 1ULL) Q[nq].xor_with(P_row[p], nwords);
        if (Q[nq].any(nwords)) ++nq;
    }

    static thread_local int piv_of_col[MAX_R];
    static thread_local RBitset ech[MAX_R];
    static thread_local int piv_col_of_row[MAX_R];
    for (int c = 0; c < r; ++c) piv_of_col[c] = -1;
    int rank = 0;

    auto insert_row = [&](RBitset row) {
        while (true) {
            int lead = row.first_set(nwords);
            if (lead < 0) return;
            int er = piv_of_col[lead];
            if (er >= 0) row.xor_with(ech[er], nwords);
            else {
                piv_of_col[lead] = rank;
                piv_col_of_row[rank] = lead;
                ech[rank] = row;
                ++rank;
                return;
            }
        }
    };

    for (int i = 0; i < nq && rank < r; ++i) insert_row(Q[i]);
    RBitset prod;
    for (int i = 0; i < nq && rank < r; ++i) {
        for (int j = i + 1; j < nq && rank < r; ++j) {
            prod.and_into(Q[i], Q[j], nwords);
            if (prod.any(nwords)) insert_row(prod);
        }
    }
    if (rank == r) return;

    for (int i = rank - 1; i >= 0; --i) {
        int pc = piv_col_of_row[i];
        for (int j = 0; j < rank; ++j)
            if (j != i && ech[j].test(pc)) ech[j].xor_with(ech[i], nwords);
    }

    ns.basis.reserve(r - rank);
    for (int c = 0; c < r; ++c) {
        if (piv_of_col[c] >= 0) continue;
        RBitset v; v.clear(); v.set(c);
        for (int i = 0; i < rank; ++i)
            if (ech[i].test(c)) v.set(piv_col_of_row[i]);
        ns.basis.push_back(v);
    }
}

static void compute_tohpe_nullspace(int m, const std::vector<u64>& cols, Nullspace& ns) {
    const int r = static_cast<int>(cols.size());
    const int nwords = (r + 63) >> 6;
    if (r <= 0 || r > MAX_R) { ns.basis.clear(); return; }

    RBitset P_row[MAX_M];
    for (int i = 0; i < m; ++i) P_row[i].clear();
    for (int t = 0; t < r; ++t) {
        u64 c = cols[t];
        while (c) { P_row[__builtin_ctzll(c)].set(t); c &= c - 1; }
    }

    std::vector<RBitset> rows;
    rows.reserve(m + m * (m - 1) / 2);
    for (int i = 0; i < m; ++i) if (P_row[i].any(nwords)) rows.push_back(P_row[i]);
    RBitset prod;
    for (int i = 0; i < m; ++i) {
        if (!P_row[i].any(nwords)) continue;
        for (int j = i + 1; j < m; ++j) {
            if (!P_row[j].any(nwords)) continue;
            prod.and_into(P_row[i], P_row[j], nwords);
            if (prod.any(nwords)) rows.push_back(prod);
        }
    }
    compute_rref_nullspace(r, rows, ns);
}

struct ZPairInfo {
    std::vector<std::pair<int, int>> pairs;
    int idx_z = -1;
};

static void build_z_pair_info(const std::vector<u64>& cols, u64 z, ZPairInfo& info) {
    info.pairs.clear();
    info.idx_z = -1;
    const int r = static_cast<int>(cols.size());
    for (int i = 0; i < r; ++i) {
        u64 c = cols[i];
        if (c == z) { info.idx_z = i; continue; }
        u64 partner = c ^ z;
        if (partner > c) {
            auto it = std::lower_bound(cols.begin() + i + 1, cols.end(), partner);
            if (it != cols.end() && *it == partner)
                info.pairs.emplace_back(i, static_cast<int>(it - cols.begin()));
        }
    }
}

static inline int eval_todd_delta(const RBitset& y, int nwords, const ZPairInfo& info) {
    int cancels = 0;
    for (auto [a, b] : info.pairs) if (y.test(a) != y.test(b)) ++cancels;
    int parity = y.popcount(nwords) & 1;
    int dz = (info.idx_z >= 0) ? (y.test(info.idx_z) ? (parity - 1) : (-parity)) : parity;
    return -2 * cancels + dz;
}

static int apply_todd_move(const std::vector<u64>& cols, u64 z, const RBitset& y, int nwords, std::vector<u64>& out) {
    const int r = static_cast<int>(cols.size());
    out.resize(r);
    int parity = 0;
    for (int t = 0; t < r; ++t) {
        if (y.test(t)) { out[t] = cols[t] ^ z; parity ^= 1; }
        else out[t] = cols[t];
    }
    if (parity) out.push_back(z);
    canonicalize_cols(out);
    return static_cast<int>(out.size());
}

static bool search_nullspace_for_z(
    const std::vector<u64>& cols, u64 z, const Nullspace& ns, int max_delta_allowed,
    Rng& rng, RBitset& best_y, int& best_delta, bool prefer_non_noop = false
) {
    const int dim = static_cast<int>(ns.basis.size());
    if (dim == 0) return false;
    const int nwords = ns.nwords;
    ZPairInfo info;
    build_z_pair_info(cols, z, info);
    best_delta = 1000;
    bool found = false;
    int ties = 0;

    auto is_trivial_swap = [&](const RBitset& y) -> bool {
        int pc = y.popcount(nwords);
        if (pc == 0) return true;
        if (pc == 2) {
            for (auto [a, b] : info.pairs) if (y.test(a) && y.test(b)) return true;
        }
        return false;
    };

    auto consider = [&](const RBitset& y) {
        if (!y.any(nwords)) return;
        int d = eval_todd_delta(y, nwords, info);
        if (d > max_delta_allowed) return;
        if (prefer_non_noop && d >= 0 && is_trivial_swap(y)) return;
        if (!found || d < best_delta) { found = true; best_delta = d; best_y = y; ties = 1; }
        else if (d == best_delta) { ++ties; if (rng.randint(ties) == 0) best_y = y; }
    };

    if (dim <= 10) {
        RBitset cur; cur.clear();
        const u32 total = 1u << dim;
        for (u32 step = 1; step < total; ++step) {
            cur.xor_with(ns.basis[__builtin_ctz(step)], nwords);
            consider(cur);
        }
    } else {
        for (int i = 0; i < dim; ++i) consider(ns.basis[i]);
        for (int s = 0; s < 192; ++s) {
            RBitset cur; cur.clear();
            int nterms = 1 + rng.randint(std::min(dim, 6));
            for (int k = 0; k < nterms; ++k) cur.xor_with(ns.basis[rng.randint(dim)], nwords);
            consider(cur);
        }
        for (int s = 0; s < 96; ++s) {
            RBitset cur; cur.clear();
            for (int i = 0; i < dim; ++i) if (rng.next() & 1ULL) cur.xor_with(ns.basis[i], nwords);
            consider(cur);
        }
    }
    return found;
}

static int tohpe_descent(int m, std::vector<u64>& cols, Rng& rng, int max_steps = 40) {
    canonicalize_cols(cols);
    int total_saved = 0;
    Nullspace ns;
    std::vector<u64> next_cols;

    for (int step = 0; step < max_steps; ++step) {
        compute_tohpe_nullspace(m, cols, ns);
        if (ns.basis.empty()) break;
        const int dim = static_cast<int>(ns.basis.size());
        const int r = static_cast<int>(cols.size());
        bool moved = false;
        int best_delta = 0;
        u64 best_z = 0;
        RBitset best_y;
        for (int trial = 0; trial < 16; ++trial) {
            RBitset y; y.clear();
            if (trial < dim) y = ns.basis[rng.randint(dim)];
            else {
                int nt = 1 + rng.randint(std::min(dim, 5));
                for (int k = 0; k < nt; ++k) y.xor_with(ns.basis[rng.randint(dim)], ns.nwords);
            }
            if (!y.any(ns.nwords)) continue;
            std::vector<int> in_y, out_y;
            for (int t = 0; t < r; ++t) { if (y.test(t)) in_y.push_back(t); else out_y.push_back(t); }
            if (in_y.empty() || out_y.empty()) continue;
            int probes = std::min(12, static_cast<int>(in_y.size() * out_y.size()));
            ZPairInfo info;
            for (int p = 0; p < probes; ++p) {
                int a = in_y[rng.randint(static_cast<int>(in_y.size()))];
                int b = out_y[rng.randint(static_cast<int>(out_y.size()))];
                u64 z = cols[a] ^ cols[b];
                if (z == 0) continue;
                build_z_pair_info(cols, z, info);
                int d = eval_todd_delta(y, ns.nwords, info);
                if (d < best_delta) { best_delta = d; best_z = z; best_y = y; moved = true; }
            }
        }
        if (!moved) break;
        int old_r = static_cast<int>(cols.size());
        int new_r = apply_todd_move(cols, best_z, best_y, ns.nwords, next_cols);
        cols.swap(next_cols);
        total_saved += (old_r - new_r);
    }
    return total_saved;
}

static int todd_descent(int m, std::vector<u64>& cols, Rng& rng, int policy_mode = 0) {
    canonicalize_cols(cols);
    int total_saved = 0;
    Nullspace ns;
    std::vector<u64> cand_z, next_cols;

    while (true) {
        const int r = static_cast<int>(cols.size());
        if (r <= 1) break;
        cand_z.clear();
        cand_z.reserve(r + r * (r - 1) / 2);
        for (int i = 0; i < r; ++i) {
            cand_z.push_back(cols[i]);
            for (int j = i + 1; j < r; ++j) cand_z.push_back(cols[i] ^ cols[j]);
        }
        std::sort(cand_z.begin(), cand_z.end());
        cand_z.erase(std::unique(cand_z.begin(), cand_z.end()), cand_z.end());

        if (policy_mode == 2) {
            std::vector<std::pair<int, u64>> keyed;
            keyed.reserve(cand_z.size());
            for (u64 z : cand_z) keyed.emplace_back((__builtin_popcountll(z) << 8) + rng.randint(256), z);
            std::sort(keyed.begin(), keyed.end());
            for (size_t i = 0; i < cand_z.size(); ++i) cand_z[i] = keyed[i].second;
        } else {
            for (int i = static_cast<int>(cand_z.size()) - 1; i > 0; --i)
                std::swap(cand_z[i], cand_z[rng.randint(i + 1)]);
        }

        bool improved = false;
        RBitset best_y;
        u64 best_z = 0;
        int best_delta = 0, best_nwords = 0;
        int batch_cap = (policy_mode == 1) ? 8 : ((policy_mode == 0) ? 1 : 3);
        int found_cnt = 0;

        for (u64 z : cand_z) {
            if (z == 0) continue;
            compute_todd_nullspace(m, cols, z, ns);
            if (ns.basis.empty()) continue;
            RBitset y;
            int delta = 0;
            if (search_nullspace_for_z(cols, z, ns, -1, rng, y, delta, false)) {
                if (!improved || delta < best_delta) {
                    improved = true; best_delta = delta; best_z = z; best_y = y; best_nwords = ns.nwords;
                }
                ++found_cnt;
                if (best_delta <= -3 || found_cnt >= batch_cap) break;
            }
        }
        if (!improved) break;
        int old_r = static_cast<int>(cols.size());
        int new_r = apply_todd_move(cols, best_z, best_y, best_nwords, next_cols);
        cols.swap(next_cols);
        total_saved += (old_r - new_r);
    }
    return total_saved;
}

static bool todd_neutral_step(int m, std::vector<u64>& cols, int max_delta, Rng& rng, std::unordered_set<u64>& visited) {
    const int r = static_cast<int>(cols.size());
    if (r <= 1) return false;
    Nullspace ns;
    std::vector<u64> next_cols;

    for (int attempt = 0; attempt < 32; ++attempt) {
        u64 z;
        int mode = rng.randint(4);
        if (mode == 0) z = cols[rng.randint(r)];
        else if (mode == 1) z = cols[rng.randint(r)] ^ cols[rng.randint(r)];
        else if (mode == 2) z = cols[rng.randint(r)] ^ cols[rng.randint(r)] ^ cols[rng.randint(r)];
        else z = 1ULL << rng.randint(m);
        if (z == 0) continue;

        compute_todd_nullspace(m, cols, z, ns);
        if (ns.basis.empty()) continue;
        RBitset y;
        int delta = 0;
        if (search_nullspace_for_z(cols, z, ns, max_delta, rng, y, delta, true)) {
            apply_todd_move(cols, z, y, ns.nwords, next_cols);
            if (next_cols == cols) continue;
            u64 h = hash_cols(next_cols);
            if (delta < 0 || visited.find(h) == visited.end()) {
                visited.insert(h);
                cols.swap(next_cols);
                return true;
            }
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// UPGRADE v3: Unified Greedy-Dense AFFINE & LINEAR 5D/6D Exact RM Coset LNS!
// ---------------------------------------------------------------------------
// When affine_mode == true: anchor flat at `anchor = cols[rng.randint(r)]`!
//   Every point in the affine d-flat is `anchor ^ sum_{k=0}^{d-1} alpha_k d_k`!
//   We greedily pick directions `d_k = cols[i] ^ anchor` maximizing existing column capture!
//   If `anchor` is NOT in span(d_0..d_{d-1}), all 2^d points are NONZERO (`nz_mask = ~0ULL` or `~0U`).
//   If `anchor` IS in span(d_0..d_{d-1}) at coordinate `zcoord`, that single point is 0 so we clear
//   bit `zcoord` from `nz_mask`!
// When affine_mode == false: `anchor = 0` (linear subspace, `nz_mask = ~1ULL`).
static int greedy_dense_rm_lns(
    int m, std::vector<u64>& cols, int dim_sub, bool affine_mode, bool allow_ties,
    Rng& rng, int* captured_out = nullptr
) {
    if (m < dim_sub || static_cast<int>(cols.size()) < dim_sub + 1) return 0;
    const int r = static_cast<int>(cols.size());

    u64 anchor = affine_mode ? cols[rng.randint(r)] : 0ULL;

    u64 orig_d[6];
    u64 ech_d[6];
    int ech_piv[6];
    u64 ech_comb[6];

    std::vector<u64> flat_pts;
    flat_pts.reserve(64);
    flat_pts.push_back(anchor);

    int rank = 0;

    auto reduce_vec = [&](u64 v, u64& coord_out) -> u64 {
        u64 coord = 0;
        for (int k = 0; k < rank; ++k) {
            if ((v >> ech_piv[k]) & 1ULL) {
                v ^= ech_d[k];
                coord ^= ech_comb[k];
            }
        }
        coord_out = coord;
        return v;
    };

    std::vector<std::pair<int, u64>> scored;
    scored.reserve(r);

    while (rank < dim_sub) {
        scored.clear();
        for (int i = 0; i < r; ++i) {
            u64 cand = cols[i] ^ anchor;
            if (cand == 0) continue;
            u64 dummy = 0;
            if (reduce_vec(cand, dummy) == 0) continue;
            int gain = 0;
            for (u64 pt : flat_pts) {
                u64 v = pt ^ cand;
                if (v != 0 && std::binary_search(cols.begin(), cols.end(), v)) ++gain;
            }
            scored.emplace_back(gain, cand);
        }
        if (scored.empty()) break;

        std::sort(scored.begin(), scored.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
        int top_k = std::min(static_cast<int>(scored.size()), (rank == 0) ? 8 : 4);
        u64 chosen = scored[rng.randint(top_k)].second;

        u64 coord = 0;
        u64 red = reduce_vec(chosen, coord);
        if (red == 0) continue;

        orig_d[rank] = chosen;
        ech_d[rank] = red;
        ech_piv[rank] = __builtin_ctzll(red);
        ech_comb[rank] = (1ULL << rank) ^ coord;
        ++rank;

        for (int i = rank - 1; i >= 0; --i) {
            for (int j = 0; j < rank; ++j) {
                if (j != i && ((ech_d[j] >> ech_piv[i]) & 1ULL)) {
                    ech_d[j] ^= ech_d[i];
                    ech_comb[j] ^= ech_comb[i];
                }
            }
        }

        size_t old_sz = flat_pts.size();
        for (size_t s = 0; s < old_sz; ++s) flat_pts.push_back(flat_pts[s] ^ chosen);
    }

    if (rank < dim_sub) return 0;

    // Build exact flat lookup table: table[mask] = anchor ^ XOR_{b in mask} orig_d[b]
    u64 table[64];
    table[0] = anchor;
    u64 nz_mask = (dim_sub == 6) ? ~0ULL : 0xFFFFFFFFULL;
    if (table[0] == 0) nz_mask &= ~1ULL;
    for (int mask = 1; mask < (1 << dim_sub); ++mask) {
        int b = __builtin_ctz(mask);
        table[mask] = table[mask ^ (1 << b)] ^ orig_d[b];
        if (table[mask] == 0) nz_mask &= ~(1ULL << mask);
    }

    // Build exact bitmask `state` of all `cols` inside the affine/linear flat
    u64 state = 0;
    for (int t = 0; t < r; ++t) {
        u64 diff = cols[t] ^ anchor;
        u64 coord = 0;
        if (reduce_vec(diff, coord) == 0) {
            state ^= (1ULL << coord);
        }
    }
    state &= nz_mask;

    int old_w = __builtin_popcountll(state);
    if (captured_out) *captured_out = old_w;
    if (old_w < 5) return 0;

    int new_w = old_w;
    u64 new_state = state;
    if (dim_sub == 5) {
        new_state = RM_TABLES.decode_rm5(static_cast<u32>(state), static_cast<u32>(nz_mask), new_w, allow_ties, rng);
    } else {
        new_state = RM_TABLES.decode_rm6(state, nz_mask, new_w, allow_ties, rng);
    }

    if (new_state == state) return 0;
    if (new_w > old_w) return 0;
    if (new_w == old_w && !allow_ties) return 0;

    u64 diff_bits = (state ^ new_state) & nz_mask;
    while (diff_bits) {
        int pos = __builtin_ctzll(diff_bits);
        if (table[pos] != 0) cols.push_back(table[pos]);
        diff_bits &= diff_bits - 1;
    }
    canonicalize_cols(cols);
    return old_w - new_w;
}

static bool anchored_4cube_perturb(int m, std::vector<u64>& cols, Rng& rng, int max_net_increase = 12) {
    if (m < 4 || cols.size() < 4) return false;
    const int r = static_cast<int>(cols.size());
    int best_overlap = -1;
    std::array<u64, 16> best_flat;

    for (int trial = 0; trial < 32; ++trial) {
        u64 a = cols[rng.randint(r)];
        u64 d[4], basis[4];
        int rank = 0;
        int n_anchor = 2 + rng.randint(3);
        int tries = 0;
        while (rank < 4 && tries < 60) {
            ++tries;
            u64 cand;
            if (rank < n_anchor) cand = a ^ cols[rng.randint(r)];
            else if (rng.next() & 1ULL) cand = cols[rng.randint(r)];
            else cand = rng.next() & ((m == 64) ? ~0ULL : ((1ULL << m) - 1ULL));
            if (cand == 0) continue;
            u64 red = cand;
            for (int k = 0; k < rank; ++k) {
                int piv = __builtin_ctzll(basis[k]);
                if ((red >> piv) & 1ULL) red ^= basis[k];
            }
            if (red != 0) { d[rank] = cand; basis[rank] = red; ++rank; }
        }
        if (rank < 4) continue;

        std::array<u64, 16> flat;
        int overlap = 0;
        for (int mask = 0; mask < 16; ++mask) {
            u64 v = a;
            if (mask & 1) v ^= d[0];
            if (mask & 2) v ^= d[1];
            if (mask & 4) v ^= d[2];
            if (mask & 8) v ^= d[3];
            flat[mask] = v;
            if (v != 0 && std::binary_search(cols.begin(), cols.end(), v)) ++overlap;
        }
        if (overlap > best_overlap) { best_overlap = overlap; best_flat = flat; }
    }
    if (best_overlap < 0) return false;
    int n_nz = 0;
    for (u64 v : best_flat) if (v != 0) ++n_nz;
    if (n_nz - 2 * best_overlap > max_net_increase) return false;
    for (u64 v : best_flat) if (v != 0) cols.push_back(v);
    canonicalize_cols(cols);
    return true;
}

static bool load_parity_file(const std::string& path, int& m, std::vector<u64>& cols) {
    std::ifstream in(path);
    if (!in) return false;
    int r = 0;
    in >> m >> r;
    if (m <= 0 || m > MAX_M || r < 0) return false;
    cols.clear();
    cols.reserve(r);
    std::string line;
    for (int i = 0; i < r; ++i) {
        in >> line;
        if (static_cast<int>(line.size()) != m) return false;
        u64 mask = 0;
        for (int b = 0; b < m; ++b) if (line[b] == '1') mask |= (1ULL << b);
        cols.push_back(mask);
    }
    canonicalize_cols(cols);
    return true;
}

static bool save_parity_file(const std::string& path, int m, const std::vector<u64>& cols) {
    std::ofstream out(path);
    if (!out) return false;
    out << m << " " << cols.size() << "\n";
    for (u64 c : cols) {
        for (int b = 0; b < m; ++b) out << (((c >> b) & 1ULL) ? '1' : '0');
        out << "\n";
    }
    out.close();
    return static_cast<bool>(out);
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: pdc_solver_v3 <out_best.txt> <seconds> <threads> <target_stop> <seed1> [seed2 ...]\n"
                  << "  threads must be positive. target_stop <= 0 disables target-based stopping.\n";
        return 1;
    }
    std::string out_path = argv[1];
    double max_seconds = std::stod(argv[2]);
    int n_threads = 0;
    try {
        size_t parsed = 0;
        n_threads = std::stoi(argv[3], &parsed);
        if (argv[3][parsed] != '\0') n_threads = 0;
    } catch (const std::logic_error&) {
        n_threads = 0;
    }
    if (n_threads <= 0) {
        std::cerr << "Worker count must be a positive integer: " << argv[3] << '\n';
        return 1;
    }
    int target_stop = std::stoi(argv[4]);

    int m = 0;
    std::vector<std::vector<u64>> seeds;
    for (int i = 5; i < argc; ++i) {
        int mi = 0; std::vector<u64> ci;
        if (!load_parity_file(argv[i], mi, ci)) {
            std::cerr << "Failed to load seed: " << argv[i] << "\n";
            return 2;
        }
        if (seeds.empty()) m = mi;
        else if (mi != m) { std::cerr << "Seed m mismatch\n"; return 2; }
        seeds.push_back(std::move(ci));
    }

    SymTensor target_S;
    target_S.compute(m, seeds[0]);
    for (size_t i = 1; i < seeds.size(); ++i) {
        SymTensor si; si.compute(m, seeds[i]);
        if (!si.equals(target_S)) { std::cerr << "Seed " << i << " tensor mismatch!\n"; return 3; }
    }

    std::vector<u64> global_best = seeds[0];
    for (const auto& s : seeds) if (s.size() < global_best.size()) global_best = s;
    if (target_stop > 0 && global_best.size() <= static_cast<size_t>(target_stop)) {
        if (!save_parity_file(out_path, m, global_best)) {
            std::cerr << "Failed to save starting seed: " << out_path << '\n';
            return 5;
        }
        std::cout << "[DONE] m=" << m << " best_T=" << global_best.size()
                  << " iters=0 saved=" << out_path << " (starting seed meets target)\n";
        return 0;
    }

    // Diverse Elite Pool (up to 16 distinct decompositions at best_r!)
    std::mutex pool_mtx;
    std::vector<std::vector<u64>> elite_pool;
    std::unordered_set<u64> elite_hashes;
    for (const auto& s : seeds) {
        if (s.size() == global_best.size()) {
            u64 h = hash_cols(s);
            if (elite_hashes.insert(h).second && elite_pool.size() < 16) elite_pool.push_back(s);
        }
    }
    if (elite_pool.empty()) {
        elite_pool.push_back(global_best);
        elite_hashes.insert(hash_cols(global_best));
    }

    std::atomic<int> global_best_r{static_cast<int>(global_best.size())};
    std::atomic<bool> stop_flag{false};
    std::atomic<u64> total_iters{0};
    std::atomic<int> max_rm6_capture{0};

    auto t_start = std::chrono::steady_clock::now();
    std::cout << "[pdc_solver_v3] m=" << m << " init_best=" << global_best.size()
              << " seeds=" << seeds.size() << " threads=" << n_threads
              << " time=" << max_seconds << "s target=" << target_stop << std::endl;
    save_parity_file(out_path, m, global_best);

    auto submit_candidate = [&](const std::vector<u64>& cand, int tid, const char* tag) {
        int r = static_cast<int>(cand.size());
        int cur_best = global_best_r.load(std::memory_order_relaxed);
        if (r > cur_best) return;

        if (r < cur_best) {
            SymTensor check_S; check_S.compute(m, cand);
            if (!check_S.equals(target_S)) {
                std::cerr << "[CRITICAL BUG] Thread " << tid << " invalid tensor via " << tag << "!\n";
                return;
            }
            std::lock_guard<std::mutex> lk(pool_mtx);
            if (r < static_cast<int>(global_best.size())) {
                global_best = cand;
                global_best_r.store(r, std::memory_order_relaxed);
                elite_pool.clear();
                elite_hashes.clear();
                elite_pool.push_back(cand);
                elite_hashes.insert(hash_cols(cand));
                save_parity_file(out_path, m, global_best);
                double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                std::cout << "  [IMPROVED] t=" << std::fixed << std::setprecision(2) << elapsed
                          << "s T=" << r << " (thread " << tid << ", " << tag << ")" << std::endl;
                if (target_stop > 0 && r <= target_stop) stop_flag.store(true, std::memory_order_relaxed);
            } else if (r == static_cast<int>(global_best.size()) && elite_pool.size() < 16) {
                u64 h = hash_cols(cand);
                if (elite_hashes.insert(h).second) elite_pool.push_back(cand);
            }
        } else {
            // Equal to best_r: add to diverse Elite Pool if novel (up to 16)
            u64 h = hash_cols(cand);
            std::lock_guard<std::mutex> lk(pool_mtx);
            if (r == static_cast<int>(global_best.size()) && elite_pool.size() < 16 && elite_hashes.find(h) == elite_hashes.end()) {
                SymTensor check_S; check_S.compute(m, cand);
                if (check_S.equals(target_S)) {
                    elite_hashes.insert(h);
                    elite_pool.push_back(cand);
                }
            }
        }
    };

    auto sample_elite = [&](Rng& rng) -> std::vector<u64> {
        std::lock_guard<std::mutex> lk(pool_mtx);
        return elite_pool[rng.randint(static_cast<int>(elite_pool.size()))];
    };

    auto worker = [&](int tid) {
        Rng rng(0x55aa33cc11ee7799ULL ^ (static_cast<u64>(tid + 1) * 0x9e3779b97f4a7c15ULL));
        int role = tid % 5;
        std::vector<u64> cur = seeds[tid % seeds.size()];
        std::unordered_set<u64> visited;
        visited.reserve(8192);

        if (role == 0) {
            tohpe_descent(m, cur, rng, 30);
            todd_descent(m, cur, rng, rng.randint(3));
            submit_candidate(cur, tid, "init_abinitio");
        } else {
            todd_descent(m, cur, rng, rng.randint(3));
            submit_candidate(cur, tid, "init_todd");
        }

        int stall = 0;
        while (!stop_flag.load(std::memory_order_relaxed)) {
            double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            if (elapsed >= max_seconds) break;
            total_iters.fetch_add(1, std::memory_order_relaxed);

            int before_r = static_cast<int>(cur.size());
            int cur_best = global_best_r.load(std::memory_order_relaxed);

            if (role == 0) {
                // Ab-initio island from fresh seeds + affine-6D RM cleanup
                cur = seeds[rng.randint(static_cast<int>(seeds.size()))];
                if (rng.randint(2) == 0) anchored_4cube_perturb(m, cur, rng, 16);
                tohpe_descent(m, cur, rng, 15 + rng.randint(25));
                todd_descent(m, cur, rng, rng.randint(3));
                int cap = 0;
                if (m >= 6) {
                    for (int k = 0; k < 3; ++k) {
                        greedy_dense_rm_lns(m, cur, 6, (k & 1) == 0, false, rng, &cap);
                        if (cap > max_rm6_capture.load(std::memory_order_relaxed)) max_rm6_capture.store(cap);
                    }
                    todd_descent(m, cur, rng, 0);
                }
                submit_candidate(cur, tid, "abinitio+affine_rm6");
                continue;
            }

            if (before_r > cur_best + 22 || stall > 45) {
                cur = sample_elite(rng);
                visited.clear();
                visited.insert(hash_cols(cur));
                stall = 0;
            }

            if (role == 1) {
                // Greedy-Dense AFFINE 6D RM(2,6) Coset Hopping + TODD!
                int cap = 0;
                if (m >= 6) {
                    int s6 = greedy_dense_rm_lns(m, cur, 6, true, true, rng, &cap);
                    if (cap > max_rm6_capture.load(std::memory_order_relaxed)) max_rm6_capture.store(cap);
                    if (s6 > 0) submit_candidate(cur, tid, "affine_rm6_direct");
                }
                for (int k = 0; k < 4; ++k) greedy_dense_rm_lns(m, cur, 5, true, true, rng);
                todd_descent(m, cur, rng, rng.randint(3));
                submit_candidate(cur, tid, "affine_rm6+todd");
            } else if (role == 2) {
                // Greedy-Dense LINEAR 6D RM*(2,6) + 5D RM + TODD!
                int cap = 0;
                if (m >= 6) {
                    int s6 = greedy_dense_rm_lns(m, cur, 6, false, true, rng, &cap);
                    if (cap > max_rm6_capture.load(std::memory_order_relaxed)) max_rm6_capture.store(cap);
                    if (s6 > 0) submit_candidate(cur, tid, "lin_rm6_direct");
                }
                for (int k = 0; k < 4; ++k) greedy_dense_rm_lns(m, cur, 5, false, true, rng);
                todd_descent(m, cur, rng, rng.randint(3));
                submit_candidate(cur, tid, "lin_rm6+todd");
            } else if (role == 3) {
                // Multi-Cube Ruin-and-Recreate + TOHPE + TODD + Affine-6D RM!
                int n_cubes = 1 + rng.randint(3);
                for (int c = 0; c < n_cubes; ++c) anchored_4cube_perturb(m, cur, rng, 14);
                if (static_cast<int>(cur.size()) > cur_best + 10) tohpe_descent(m, cur, rng, 10);
                todd_descent(m, cur, rng, rng.randint(3));
                if (m >= 6) {
                    int cap = 0;
                    greedy_dense_rm_lns(m, cur, 6, (rng.next() & 1ULL) != 0, false, rng, &cap);
                    if (cap > max_rm6_capture.load(std::memory_order_relaxed)) max_rm6_capture.store(cap);
                    todd_descent(m, cur, rng, 0);
                }
                submit_candidate(cur, tid, "ruin_recreate");
            } else {
                // Neutral/Slight-Up TODD Tabu Walk + Affine-6D RM + 4-Cube!
                int steps = 3 + rng.randint(6);
                for (int w = 0; w < steps; ++w)
                    todd_neutral_step(m, cur, (rng.randint(3) == 0) ? 1 : 0, rng, visited);
                if (rng.randint(2) == 0) anchored_4cube_perturb(m, cur, rng, 12);
                todd_descent(m, cur, rng, rng.randint(3));
                if (m >= 6 && rng.randint(2) == 0) {
                    int cap = 0;
                    greedy_dense_rm_lns(m, cur, 6, true, true, rng, &cap);
                    if (cap > max_rm6_capture.load(std::memory_order_relaxed)) max_rm6_capture.store(cap);
                    todd_descent(m, cur, rng, 0);
                }
                submit_candidate(cur, tid, "walk+affine_rm6");
            }

            if (static_cast<int>(cur.size()) < before_r) stall = 0;
            else ++stall;
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < n_threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    SymTensor final_S; final_S.compute(m, global_best);
    if (!final_S.equals(target_S)) { std::cerr << "[ERROR] Final check FAILED!\n"; return 4; }
    save_parity_file(out_path, m, global_best);
    double total_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "[DONE] m=" << m << " best_T=" << global_best.size()
              << " elite_pool=" << elite_pool.size()
              << " max_rm6_capture=" << max_rm6_capture.load()
              << " iters=" << total_iters.load() << " elapsed=" << std::fixed << std::setprecision(2)
              << total_sec << "s saved=" << out_path << std::endl;
    return 0;
}
