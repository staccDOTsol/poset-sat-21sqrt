// Independent exhaustive check for k=3, r=4..6. Search for an induced
// embedding of the five labeled points, without family-index bit masks.
#include "family.hpp"

#include <array>
#include <iostream>
#include <string>

using namespace std;

namespace {

enum Role { M1, M2, M3, U, V };

bool edge(Role a, Role b) {
    return (a <= M3 && b == U) || (a == M3 && b == V);
}

bool proper(uint32_t a, uint32_t b) {
    return a != b && (a | b) == b;
}

// Each new point has an edge to an earlier point. This lets us enumerate
// just its possible neighbors, testing both directions for every prior pair.
using Plan = array<Role, 5>;
constexpr Plan plans[] = {
    {M1, U, M3, V, M2}, {M2, U, M3, V, M1}, {M3, U, V, M1, M2},
    {U, M3, V, M1, M2}, {V, M3, U, M1, M2}
};

class Embedding {
    vector<uint32_t> values;
    const size_t m;
    vector<vector<size_t>> above, below;
    array<size_t, 5> assigned{};

    // All neighbors of a fixed point must come from the original family.
    void index(size_t i) {
        above[i].clear();
        below[i].clear();
        for (size_t j = 0; j < m; ++j) {
            if (proper(values[i], values[j])) above[i].push_back(j);
            if (proper(values[j], values[i])) below[i].push_back(j);
        }
    }

    bool match(const Plan& plan, size_t depth) {
        if (depth == plan.size()) return true;
        const Role next = plan[depth];
        for (size_t i = 0; i < depth; ++i) {
            const Role prev = plan[i];
            if (!edge(prev, next) && !edge(next, prev)) continue;
            const auto& candidates = edge(prev, next) ? above[assigned[prev]]
                                                      : below[assigned[prev]];
            for (size_t j : candidates) {
                const auto x = values[j];
                const bool fits = all_of(plan.begin(), plan.begin() + depth, [&](Role other) {
                    const auto y = values[assigned[other]];
                    return x != y && proper(x, y) == edge(next, other)
                                  && proper(y, x) == edge(other, next);
                });
                if (!fits) continue;
                assigned[next] = j;
                if (match(plan, depth + 1)) return true;
            }
            // One mandatory edge already gave every possible candidate.
            return false;
        }
        throw logic_error("disconnected search order");
    }

public:
    explicit Embedding(const vector<uint32_t>& F)
        : values(F), m(F.size()), above(m + 1), below(m + 1) {
        for (size_t i = 0; i < m; ++i) index(i);
        for (size_t i = 0; i < m; ++i) {
            assigned[U] = i;
            if (match(plans[U], 1)) throw logic_error("base family contains N+");
        }
        values.resize(m + 1);
    }

    bool creates_Nplus(uint32_t x) {
        values[m] = x;
        index(m);
        for (auto first : {U, V, M1, M2, M3}) {
            assigned[first] = m;
            if (match(plans[first], 1)) return true;
        }
        return false;
    }
};

void verify(int r) {
    constexpr uint32_t expected[] = {65483, 131010, 262073};
    const auto family = poset::build_family(3, r);
    const auto& F = family.sets;
    const auto total = 1U << (12 + r);
    if (family.n != 12 + r || F.size() != total - expected[r - 4])
        throw logic_error("wrong family dimensions");
    Embedding search(F);
    uint32_t checked = 0;
    for (uint32_t x = 0; x < total; ++x) {
        if (binary_search(F.begin(), F.end(), x)) continue;
        if (!search.creates_Nplus(x))
            throw runtime_error("unsaturated mask " + to_string(x));
        ++checked;
    }
    if (checked != expected[r - 4]) throw runtime_error("incomplete outside coverage");
    cout << "k=3 r=" << r << " n=" << family.n << " size=" << F.size()
         << " free=1 checked=" << checked << " unsat=0\n";
}

}  // namespace

int main(int argc, char**) {
    if (argc != 1) return 2;
    int completed = 0;
    for (int r = 4; r <= 6; ++r) {
        try {
            verify(r);
            ++completed;
        } catch (const exception& e) {
            cerr << "k=3 r=" << r << ": " << e.what() << '\n';
            return 1;
        }
    }
    if (completed != 3) {
        cerr << "incomplete case coverage\n";
        return 1;
    }
    return cout.flush() ? 0 : 1;
}
