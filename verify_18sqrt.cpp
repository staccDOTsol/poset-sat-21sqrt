// Fast C++17 exact verifier for the 21*sqrt(n-3) + 8 (12*sqrt(n-3) + 8 for r <= k)
// N^+-saturated family construction improving arXiv:2612.44961v1 Theorem 2
// (which gave 300*sqrt(n-3) + 8).
// Author: @staccoverflow
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

static inline bool is_sub(uint32_t a, uint32_t b) {
    return a != b && (a & b) == a;
}

static bool is_Nplus_free_masks(const uint32_t* F, int m, uint64_t* sub, uint64_t* below) {
    for (int i = 0; i < m; i++) {
        uint64_t sm = 0, bm = 0;
        uint32_t fi = F[i];
        for (int j = 0; j < m; j++) {
            uint32_t fj = F[j];
            if (fi != fj) {
                if ((fi & fj) == fi) sm |= (1ULL << j);
                if ((fi & fj) == fj) bm |= (1ULL << j);
            }
        }
        sub[i] = sm;
        below[i] = bm;
    }
    for (int u = 0; u < m; u++) {
        uint64_t bu = below[u];
        if (__builtin_popcountll(bu) < 3) continue;
        for (int v = 0; v < m; v++) {
            if (v == u) continue;
            if ((sub[u] >> v) & 1ULL) continue;
            if ((sub[v] >> u) & 1ULL) continue;
            uint64_t both = bu & below[v];
            if (!both) continue;
            uint64_t only_u = bu & ~below[v];
            if (__builtin_popcountll(only_u) < 2) continue;
            int ou[64], no = 0;
            uint64_t tmp = only_u;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                ou[no++] = x;
            }
            for (int i = 0; i < no; i++) {
                int a = ou[i];
                for (int j = i + 1; j < no; j++) {
                    int b = ou[j];
                    if ((sub[a] >> b) & 1ULL) continue;
                    if ((sub[b] >> a) & 1ULL) continue;
                    uint64_t cand = both;
                    while (cand) {
                        int c = __builtin_ctzll(cand);
                        cand &= cand - 1;
                        if (((sub[c] >> a) & 1ULL) || ((sub[a] >> c) & 1ULL)) continue;
                        if (((sub[c] >> b) & 1ULL) || ((sub[b] >> c) & 1ULL)) continue;
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

static bool is_Nplus_free_big(const vector<uint32_t>& F) {
    int m = (int)F.size();
    vector<vector<uint8_t>> sub(m, vector<uint8_t>(m, 0));
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            if (is_sub(F[i], F[j])) sub[i][j] = 1;
    for (int u = 0; u < m; u++) {
        for (int v = 0; v < m; v++) {
            if (u == v || sub[u][v] || sub[v][u]) continue;
            vector<int> both, only_u;
            for (int x = 0; x < m; x++) {
                if (sub[x][u]) {
                    if (sub[x][v]) both.push_back(x);
                    else only_u.push_back(x);
                }
            }
            if (both.empty() || only_u.size() < 2) continue;
            for (size_t i = 0; i < only_u.size(); i++) {
                int a = only_u[i];
                for (size_t j = i + 1; j < only_u.size(); j++) {
                    int b = only_u[j];
                    if (sub[a][b] || sub[b][a]) continue;
                    for (int c : both) {
                        if (!sub[c][a] && !sub[a][c] && !sub[c][b] && !sub[b][c])
                            return false;
                    }
                }
            }
        }
    }
    return true;
}

// Fast incremental check: given base N^+-free F, test if F u {x} contains N^+.
static bool add_creates_Nplus(const vector<uint32_t>& F, uint32_t x,
                              const vector<uint64_t>& base_sub,
                              const vector<uint64_t>& base_below,
                              int m) {
    // Only need to check N^+ copies involving x!
    // Precompute sub_x = {j : x < F[j]}, below_x = {j : F[j] < x}
    uint64_t sub_x = 0, below_x = 0;
    for (int j = 0; j < m; j++) {
        uint32_t fj = F[j];
        if (fj == x) continue;
        if ((x & fj) == x) sub_x |= (1ULL << j);
        if ((x & fj) == fj) below_x |= (1ULL << j);
    }
    // Helper: is i < j? (i, j in 0..m where m is x)
    auto is_lt = [&](int i, int j) -> bool {
        if (i == j) return false;
        if (i == m) return (sub_x >> j) & 1ULL;
        if (j == m) return (below_x >> i) & 1ULL;
        return (base_sub[i] >> j) & 1ULL;
    };
    auto get_below = [&](int u) -> uint64_t {
        if (u == m) return below_x;
        return base_below[u] | (((sub_x >> u) & 1ULL) ? (1ULL << m) : 0ULL);
    };
    auto check_uv = [&](int u, int v) -> bool {
        if (u == v || is_lt(u, v) || is_lt(v, u)) return false;
        uint64_t bu = get_below(u);
        uint64_t bv = get_below(v);
        uint64_t both = bu & bv;
        if (!both) return false;
        uint64_t only_u = bu & ~bv;
        if (__builtin_popcountll(only_u) < 2) return false;
        bool uv_has_x = (u == m || v == m);
        int ou[65], no = 0;
        uint64_t t = only_u;
        while (t) {
            int idx = __builtin_ctzll(t);
            t &= t - 1;
            ou[no++] = idx;
        }
        for (int i = 0; i < no; i++) {
            int a = ou[i];
            for (int j = i + 1; j < no; j++) {
                int b = ou[j];
                if (is_lt(a, b) || is_lt(b, a)) continue;
                uint64_t cand = both;
                while (cand) {
                    int c = __builtin_ctzll(cand);
                    cand &= cand - 1;
                    if (!uv_has_x && a != m && b != m && c != m) continue;
                    if (is_lt(c, a) || is_lt(a, c)) continue;
                    if (is_lt(c, b) || is_lt(b, c)) continue;
                    return true;
                }
            }
        }
        return false;
    };
    // Case 1: x is u or v
    for (int j = 0; j < m; j++) {
        if (check_uv(m, j) || check_uv(j, m)) return true;
    }
    // Case 2: x is below u (either in only_u or in both)
    uint64_t su = sub_x;
    while (su) {
        int u = __builtin_ctzll(su);
        su &= su - 1;
        for (int v = 0; v < m; v++) {
            if (check_uv(u, v)) return true;
        }
    }
    return false;
}

static vector<uint32_t> build_disjoint_chains(int k, int r, int& out_n) {
    vector<int> c0_elems;
    c0_elems.push_back(0);
    for (int t = 0; t < r; t++) c0_elems.push_back(k * k + t);
    int M = k * k + r;
    int n = M + 3;
    out_n = n;
    uint32_t fg = (1U << M) - 1U;
    uint32_t fn = (1U << n) - 1U;
    uint32_t w[3] = {1U << M, 1U << (M + 1), 1U << (M + 2)};
    uint32_t c0_mask = 0;
    for (int e : c0_elems) c0_mask |= (1U << e);

    auto cell_mask = [&](int row, int col) -> uint32_t {
        if (row == 0 && col == 0) return c0_mask;
        return 1U << (row * k + col);
    };

    vector<uint32_t> P[3];
    P[0].assign(k, 0); P[1].assign(k, 0); P[2].assign(k, 0);
    for (int row = 0; row < k; row++) {
        for (int col = 0; col < k; col++) {
            uint32_t cm = cell_mask(row, col);
            P[0][col] |= cm;
            P[1][row] |= cm;
            P[2][(row + col) % k] |= cm;
        }
    }

    vector<uint32_t> F;
    F.push_back(0);
    F.push_back(fn);
    for (int p = 0; p < 3; p++) {
        uint32_t a = w[p], b = w[(p + 1) % 3];
        for (int i = 0; i < k; i++) {
            F.push_back(P[p][i] | a);
            F.push_back((fg ^ P[p][i]) | a | b);
        }
        F.push_back(a | b);
        F.push_back(fg | a);
        uint32_t A0 = P[p][0];
        uint32_t A0_base = A0 ^ c0_mask;
        uint32_t A0_comp = fg ^ A0;
        uint32_t St = 0, Sp = 0;
        for (int t = 0; t < r; t++) {
            St |= (1U << c0_elems[t]);
            Sp |= (1U << c0_elems[r - t]);
            F.push_back(A0_base | St | a);
            F.push_back(A0_comp | Sp | a | b);
        }
    }
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

static vector<uint32_t> build_distinct_size2(int k, int r, int& out_n) {
    // Place the r extra elements (0 <= r <= 2*k) in DISTINCT cells:
    //   first k on main diagonal (i, i)
    //   next k on shifted diagonal (i, (i+1) % k)
    // Every cell has size 1 or 2!
    // Each size-2 cell c_j = {base_j, extra_j} gets:
    //   in each partition P_p (for the block A containing c_j):
    //     lower set:  (A \ {extra_j}) u {w_p}        (keeps base_j, drops extra_j)
    //     upper set:  (A^c u {extra_j}) u {w_p, w_{p+1}} (keeps extra_j, drops base_j)
    int M = k * k + r;
    int n = M + 3;
    out_n = n;
    uint32_t fg = (1U << M) - 1U;
    uint32_t fn = (1U << n) - 1U;
    uint32_t w[3] = {1U << M, 1U << (M + 1), 1U << (M + 2)};

    vector<pair<int, int>> extras;
    for (int t = 0; t < r; t++) {
        if (t < k) extras.push_back({t, t});
        else extras.push_back({t - k, (t - k + 1) % k});
    }
    vector<vector<uint32_t>> cell_mask(k, vector<uint32_t>(k, 0));
    for (int row = 0; row < k; row++)
        for (int col = 0; col < k; col++)
            cell_mask[row][col] = 1U << (row * k + col);
    for (int t = 0; t < r; t++) {
        auto [row, col] = extras[t];
        cell_mask[row][col] |= (1U << (k * k + t));
    }

    vector<uint32_t> P[3];
    P[0].assign(k, 0); P[1].assign(k, 0); P[2].assign(k, 0);
    for (int row = 0; row < k; row++) {
        for (int col = 0; col < k; col++) {
            uint32_t cm = cell_mask[row][col];
            P[0][col] |= cm;
            P[1][row] |= cm;
            P[2][(row + col) % k] |= cm;
        }
    }

    vector<uint32_t> F;
    F.push_back(0);
    F.push_back(fn);
    for (int p = 0; p < 3; p++) {
        uint32_t a = w[p], b = w[(p + 1) % 3];
        for (int i = 0; i < k; i++) {
            F.push_back(P[p][i] | a);
            F.push_back((fg ^ P[p][i]) | a | b);
        }
        F.push_back(a | b);
        F.push_back(fg | a);
        // Group size-2 cells by their block idx in partition p, and emit a CHAIN!
        vector<vector<uint32_t>> blk_ex(k);
        for (int t = 0; t < r; t++) {
            auto [row, col] = extras[t];
            int idx = (p == 0) ? col : (p == 1 ? row : (row + col) % k);
            blk_ex[idx].push_back(1U << (k * k + t));
        }
        for (int i = 0; i < k; i++) {
            uint32_t A = P[p][i];
            if (blk_ex[i].size() == 1) {
                uint32_t ex = blk_ex[i][0];
                F.push_back((A ^ ex) | a);
                F.push_back(((fg ^ A) | ex) | a | b);
            } else if (blk_ex[i].size() == 2) {
                uint32_t e1 = blk_ex[i][0], e2 = blk_ex[i][1];
                F.push_back((A ^ e1) | a);
                F.push_back((A ^ e1 ^ e2) | a);
                F.push_back(((fg ^ A) | e1) | a | b);
                F.push_back(((fg ^ A) | e2) | a | b);
                F.push_back(((fg ^ A) | e1 | e2) | a | b);
            }
        }
    }
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

int main() {
    for (int r = 0; r <= 6; r++) {
        int n;
        auto F = build_distinct_size2(3, r, n);
        int m = (int)F.size();
        bool free = is_Nplus_free_big(F);
        int unsat = 0;
        if (free && m < 63 && n <= 18) {
            vector<uint64_t> sub(m, 0), below(m, 0);
            for (int i = 0; i < m; i++)
                for (int j = 0; j < m; j++)
                    if (is_sub(F[i], F[j])) {
                        sub[i] |= (1ULL << j);
                        below[j] |= (1ULL << i);
                    }
            vector<uint8_t> inF(1U << n, 0);
            for (uint32_t x : F) inF[x] = 1;
            uint32_t total = 1U << n;
            for (uint32_t s = 0; s < total; s++) {
                if (inF[s]) continue;
                if (!add_creates_Nplus(F, s, sub, below, m)) {
                    unsat++;
                    if (unsat == 1) {
                        cout << "  first unsat s = {";
                        bool f = true;
                        for (int b = 0; b < n; b++) if ((s >> b) & 1) { if (!f) cout << ","; cout << b; f = false; }
                        cout << "}\n";
                    }
                }
            }
        }
        int formula = (r <= 3) ? (6 * 3 + 8 + 6 * r) : (3 * 3 + 9 * r + 8);
        cout << "k=3, r=" << r << ", n=" << n << ": |F|=" << m
             << " (formula=" << formula << ", IJ=" << 300 * 3 + 8 << ")"
             << ", free=" << free
             << (m < 63 ? (", unsat=" + to_string(unsat)) : ", unsat=SKIP")
             << ((free && m < 63 && unsat == 0) ? " SATURATED!" : "") << "\n";
    }
    return 0;
}
