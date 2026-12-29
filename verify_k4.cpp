#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

static inline bool is_sub(uint32_t a, uint32_t b) { return a != b && (a & b) == a; }

static bool is_Nplus_free(const vector<uint32_t>& F) {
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

static bool has_Nplus_with(const vector<uint32_t>& F, uint32_t x) {
    // Check if adding x to an N^+-free family F creates an N^+
    int m = (int)F.size();
    vector<uint32_t> G = F;
    G.push_back(x);
    return !is_Nplus_free(G);
}

static vector<uint32_t> build_family(int k, int r, int& out_n) {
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
            P[0][col] |= cm; P[1][row] |= cm; P[2][(row + col) % k] |= cm;
        }
    }
    vector<uint32_t> F;
    F.push_back(0); F.push_back(fn);
    for (int p = 0; p < 3; p++) {
        uint32_t a = w[p], b = w[(p + 1) % 3];
        for (int i = 0; i < k; i++) {
            F.push_back(P[p][i] | a);
            F.push_back((fg ^ P[p][i]) | a | b);
        }
        F.push_back(a | b); F.push_back(fg | a);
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
    mt19937 rng(20261229);
    for (int k : {3, 4}) {
        for (int r = 0; r <= 2 * k; r++) {
            int n;
            auto F = build_family(k, r, n);
            int m = (int)F.size();
            int formula = (r <= k) ? (6 * k + 8 + 6 * r) : (3 * k + 9 * r + 8);
            bool free = is_Nplus_free(F);
            // Spot-check random subsets + ALL targeted Case 2c / Case 3 subsets!
            int unsat = 0;
            uint32_t full = (1U << n) - 1U;
            int trials = (k == 4) ? 200 : 0;
            vector<uint32_t> sortedF = F;
            for (int t = 0; t < trials; t++) {
                uint32_t x = rng() & full;
                if (binary_search(sortedF.begin(), sortedF.end(), x)) continue;
                if (!has_Nplus_with(F, x)) unsat++;
            }
            // Targeted check of ALL Subcase 2c & Case 3 boundary sets for k=4
            if (k == 4) {
                uint32_t fg = (1U << (k*k + r)) - 1U;
                uint32_t w[3] = {1U << (k*k+r), 1U << (k*k+r+1), 1U << (k*k+r+2)};
                for (int p = 0; p < 3; p++) {
                    uint32_t a = w[p], b = w[(p+1)%3];
                    // Test every subset of extras in each block
                    for (int i = 0; i < k; i++) {
                        // reconstruct block A and its extras
                        uint32_t A = 0;
                        vector<uint32_t> exs;
                        for (int row = 0; row < k; row++)
                            for (int col = 0; col < k; col++) {
                                int idx = (p == 0) ? col : (p == 1 ? row : (row + col) % k);
                                if (idx == i) A |= (1U << (row * k + col));
                            }
                        for (int t = 0; t < r; t++) {
                            int row = (t < k) ? t : (t - k);
                            int col = (t < k) ? t : ((t - k + 1) % k);
                            int idx = (p == 0) ? col : (p == 1 ? row : (row + col) % k);
                            if (idx == i) {
                                uint32_t ex = 1U << (k*k + t);
                                A |= ex; exs.push_back(ex);
                            }
                        }
                        if (exs.empty()) continue;
                        // Test all 3^|exs| choices of {base}, {ex}, {base, ex} on each size-2 cell
                        int ne = (int)exs.size();
                        int pw = (ne == 1) ? 3 : 9;
                        for (int code = 0; code < pw; code++) {
                            uint32_t Y = A;
                            uint32_t Yc = fg ^ A;
                            int tmp = code;
                            for (int j = 0; j < ne; j++) {
                                int c = tmp % 3; tmp /= 3;
                                uint32_t ex = exs[j];
                                // find base bit of ex
                                int t_idx = __builtin_ctz(ex) - k*k;
                                int row = (t_idx < k) ? t_idx : (t_idx - k);
                                int col = (t_idx < k) ? t_idx : ((t_idx - k + 1) % k);
                                uint32_t bs = 1U << (row * k + col);
                                if (c == 0) { Y ^= ex; Yc |= bs; }
                                else if (c == 1) { Y ^= bs; Yc |= ex; }
                                else { /* keep both in Y, neither in Yc */ }
                            }
                            uint32_t x1 = Y | a;
                            uint32_t x2 = Yc | a | b;
                            if (!binary_search(sortedF.begin(), sortedF.end(), x1)) {
                                if (!has_Nplus_with(F, x1)) {
                                    unsat++;
                                    cout << "  UNSAT 2c at k=" << k << " r=" << r << " p=" << p << " i=" << i << " code=" << code << "\n";
                                }
                            }
                            if (!binary_search(sortedF.begin(), sortedF.end(), x2)) {
                                if (!has_Nplus_with(F, x2)) {
                                    unsat++;
                                    cout << "  UNSAT 3  at k=" << k << " r=" << r << " p=" << p << " i=" << i << " code=" << code << "\n";
                                }
                            }
                        }
                    }
                }
            }
            cout << "k=" << k << ", r=" << r << ", n=" << n
                 << ": |F|=" << m << " (formula=" << formula << ", IJ=" << 300*k+8 << ")"
                 << ", free=" << free << ", unsat_hits=" << unsat << "\n";
        }
    }
    return 0;
}
