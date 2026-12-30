#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include "family.hpp"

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

// The caller has checked base freeness. Recheck the entire enlarged family.
static void check_extension(const vector<uint32_t>& F, uint32_t x, int& checked) {
    vector<uint32_t> G = F;
    G.push_back(x);
    if (is_Nplus_free(G))
        throw runtime_error("unsaturated outside mask " + to_string(x));
    ++checked;
}

static void check_samples(const poset::Family& family, int r, int doubles, mt19937& rng) {
    constexpr int k = 4;
    const auto& F = family.sets;
    const uint32_t full = (1U << family.n) - 1U;
    int draws = 0, random_checked = 0;
    for (; draws < 200; ++draws) {
        const uint32_t x = rng() & full;
        if (!binary_search(F.begin(), F.end(), x))
            check_extension(F, x, random_checked);
    }
    if (draws != 200 || random_checked != 200)
        throw runtime_error("incomplete seeded outside sample");

    const int M = k*k + r;
    const uint32_t grid = (1U << M) - 1U;
    int patterns = 0, lower_checked = 0, upper_checked = 0;
    set<uint32_t> candidates;
    auto check_boundary = [&](uint32_t x, int& checked) {
        if (!candidates.insert(x).second)
            throw runtime_error("duplicate boundary mask " + to_string(x));
        if (!binary_search(F.begin(), F.end(), x))
            check_extension(F, x, checked);
    };
    for (int p = 0; p < 3; ++p) {
        const uint32_t a = 1U << (M + p), b = 1U << (M + (p + 1) % 3);
        auto block = [p](int row, int col) {
            return p == 0 ? col : (p == 1 ? row : (row + col) % k);
        };
        for (int i = 0; i < k; ++i) {
            // Reconstruct each block independently of the family builder.
            uint32_t A = 0;
            vector<pair<uint32_t, uint32_t>> cells;
            for (int row = 0; row < k; ++row)
                for (int col = 0; col < k; ++col)
                    if (block(row, col) == i) A |= 1U << (row*k + col);
            for (int t = 0; t < r; ++t) {
                int row = t < k ? t : t - k;
                int col = t < k ? row : (row + 1) % k;
                if (block(row, col) != i) continue;
                uint32_t extra = 1U << (k*k + t);
                A |= extra;
                cells.emplace_back(1U << (row*k + col), extra);
            }
            if (cells.empty()) continue;
            if (cells.size() > 2) throw runtime_error("too many extras in block");

            // Each doubled cell contributes base, extra, or both to Y.
            // The Case 3 missing part meets every cell just like Case 2c's Y.
            int choices = cells.size() == 1 ? 3 : 9;
            for (int code = 0; code < choices; ++code) {
                uint32_t Y = A;
                int digits = code;
                for (auto [base, extra] : cells) {
                    if (digits % 3 == 0) Y ^= extra;
                    if (digits % 3 == 1) Y ^= base;
                    digits /= 3;
                }
                check_boundary(Y | a, lower_checked);
                check_boundary((grid ^ Y) | a | b, upper_checked);
                ++patterns;
            }
        }
    }

    // Per single block, 2 of 3 patterns are members on each side. Per double,
    // 3 of 9 lower and 4 of 9 upper patterns are members.
    const int singles = 3*r - 2*doubles;
    if (patterns != 3*singles + 9*doubles || candidates.size() != 2U*patterns ||
        lower_checked != singles + 6*doubles || upper_checked != singles + 5*doubles)
        throw runtime_error("incomplete boundary coverage");
    cout << " draws=" << draws << " random_checked=" << random_checked
         << " patterns=" << patterns << " case2c_checked=" << lower_checked
         << " case3_checked=" << upper_checked << " unsat=0";
}

int main(int argc, char**) {
    if (argc != 1) {
        cerr << "verify_k4 takes no arguments\n";
        return 2;
    }
    mt19937 rng(20261229);
    int free_cases = 0, sampled_cases = 0;
    for (int k : {3, 4}) {
        for (int r = 0; r <= 2*k; ++r) {
            try {
                const auto family = poset::build_family(k, r);
                // Rows and columns double from the second diagonal onward.
                // For k=4 each pass repeats after two cells in the cyclic
                // partition, on disjoint even and odd indices.
                int second = max(0, r-k);
                int diagonal = k == 3 ? second : max(0, min(r,k)-2) + max(0, second-2);
                int doubles = 2*second + diagonal;
                int formula = 6*k + 8 + 6*r + doubles;
                if (family.n != k*k + r + 3 || family.formula != formula ||
                    family.sets.size() != static_cast<size_t>(formula))
                    throw runtime_error("wrong family dimensions");
                if (!is_Nplus_free(family.sets)) throw runtime_error("base family contains N+");
                ++free_cases;
                cout << "k=" << k << " r=" << r << " n=" << family.n
                     << " size=" << family.sets.size() << " formula=" << formula << " free=1";
                if (k == 4) {
                    check_samples(family, r, doubles, rng);
                    ++sampled_cases;
                }
                cout << '\n';
            } catch (const exception& e) {
                cerr << "k=" << k << " r=" << r << " " << e.what() << '\n';
                return 1;
            }
        }
    }
    if (free_cases != 16 || sampled_cases != 9) {
        cerr << "incomplete case coverage\n";
        return 1;
    }
    return cout.flush() ? 0 : 1;
}
