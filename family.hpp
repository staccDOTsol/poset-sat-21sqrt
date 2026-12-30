#pragma once

#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace poset {

struct Family {
    int n;
    int formula;
    std::vector<std::uint32_t> sets;
};

// Bit order: row-major bases, extras in placement order, then w0, w1, w2.
// Only the two grids covered by the companions are supported (n <= 27).
inline Family build_family(int k, int r) {
    using std::uint32_t;
    if ((k != 3 && k != 4) || r < 0 || r > 2 * k)
        throw std::invalid_argument("unsupported grid or extra count");
    const int M = k * k + r;
    const int n = M + 3;
    const uint32_t grid = (1U << M) - 1;
    const uint32_t full = (1U << n) - 1;
    std::vector<uint32_t> sets{0, full};
    int doubles = 0;

    for (int p = 0; p < 3; ++p) {
        const uint32_t a = 1U << (M + p);
        const uint32_t b = 1U << (M + (p + 1) % 3);
        auto index = [p, k](int row, int col) {
            return p == 0 ? col : p == 1 ? row : (row + col) % k;
        };
        std::vector<uint32_t> blocks(k, 0);
        std::vector<std::vector<uint32_t>> extras(k);
        for (int row = 0; row < k; ++row)
            for (int col = 0; col < k; ++col)
                blocks[index(row, col)] |= 1U << (row * k + col);
        for (int t = 0; t < r; ++t) {
            const int row = t % k;
            const int col = (row + t / k) % k;
            const int i = index(row, col);
            const uint32_t e = 1U << (k * k + t);
            blocks[i] |= e;
            extras[i].push_back(e);
        }

        sets.push_back(a | b);
        sets.push_back(grid | a);
        for (int i = 0; i < k; ++i) {
            const uint32_t lower = blocks[i] | a;
            const uint32_t upper = (grid ^ blocks[i]) | a | b;
            sets.push_back(lower);
            sets.push_back(upper);
            if (extras[i].empty()) continue;
            if (extras[i].size() > 2) throw std::logic_error("too many extras in block");
            const uint32_t e1 = extras[i][0];
            sets.push_back(lower ^ e1);
            sets.push_back(upper | e1);
            if (extras[i].size() == 2) {
                // Lower deletions are prefixes. Upper additions are ALL subsets.
                const uint32_t e2 = extras[i][1];
                sets.push_back(lower ^ e1 ^ e2);
                sets.push_back(upper | e2);
                sets.push_back(upper | e1 | e2);
                ++doubles;
            }
        }
    }
    std::sort(sets.begin(), sets.end());
    const int formula = 6 * k + 8 + 6 * r + doubles;
    if (static_cast<int>(sets.size()) != formula || sets.back() != full ||
        std::adjacent_find(sets.begin(), sets.end()) != sets.end())
        throw std::logic_error("wrong family size, invalid or duplicate mask");
    return {n, formula, sets};
}

}  // namespace poset
