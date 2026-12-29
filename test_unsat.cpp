#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

static inline bool is_sub(uint32_t a, uint32_t b) { return a != b && (a & b) == a; }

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

static vector<uint32_t> build_ordered(int k, int r, int& out_n) {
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
            uint32_t drop = 0, add = 0;
            for (uint32_t ex : blk_ex[i]) {
                drop |= ex; add |= ex;
                F.push_back((A ^ drop) | a);
                F.push_back(((fg ^ A) | add) | a | b);
            }
        }
    }
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

int main() {
    for (int r = 4; r <= 6; r++) {
        int n;
        auto F = build_ordered(3, r, n);
        uint32_t total = 1U << n;
        vector<uint8_t> inF(total, 0);
        for (uint32_t x : F) inF[x] = 1;
        vector<uint32_t> unsat;
        for (uint32_t s = 0; s < total; s++) {
            if (inF[s]) continue;
            F.push_back(s);
            if (is_Nplus_free_big(F)) unsat.push_back(s);
            F.pop_back();
        }
        cout << "k=3, r=" << r << ", n=" << n << ": |F|=" << F.size() << ", unsat=" << unsat.size() << "\n";
        // Greedily add from unsat to saturate
        int added = 0;
        for (uint32_t s : unsat) {
            F.push_back(s);
            if (is_Nplus_free_big(F)) added++;
            else F.pop_back();
        }
        // Verify fully saturated
        int rem = 0;
        vector<uint8_t> inG(total, 0);
        for (uint32_t x : F) inG[x] = 1;
        for (uint32_t s = 0; s < total; s++) {
            if (inG[s]) continue;
            F.push_back(s);
            if (is_Nplus_free_big(F)) rem++;
            F.pop_back();
        }
        cout << "  after greedy: |F_sat|=" << F.size() << " (added=" << added << ", remaining unsat=" << rem << ")\n";
    }
    return 0;
}
