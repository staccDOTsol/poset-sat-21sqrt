// Exhaustive verifier for k=3, 0 <= r <= 6. Author: @staccoverflow
#include "family.hpp"

#include <bitset>
#include <iostream>

using namespace std;

namespace {

// These bits index family MEMBERS, not ground elements. Index m is reserved
// for the outside set, including when m=71. All index pairs involving m are
// overwritten on each trial. The base order remains unchanged.
class Order {
    static constexpr size_t capacity = 72;
    using Mask = bitset<capacity>;
    const vector<uint32_t>& sets;
    const size_t m;
    Mask below[capacity], incomparable[capacity];

    void relate(size_t i, uint32_t x) {
        for (size_t j = 0; j < i; ++j) {
            const auto y = sets[j];
            const auto common = x & y;
            below[i][j] = common == y && x != y;
            below[j][i] = common == x && x != y;
            const bool inc = common != x && common != y;
            incomparable[i][j] = inc;
            incomparable[j][i] = inc;
        }
    }

    // For incomparable maxima u,v choose m3 below both and two incomparable
    // elements m1,m2 below u and incomparable with v and m3 (IsNPlus).
    bool witness(size_t u, size_t v) const {
        if (!incomparable[u][v]) return false;
        const Mask both = below[u] & below[v];
        if (both.none()) return false;
        const Mask only_u = below[u] & incomparable[v];
        if (only_u.count() < 2) return false;
        for (size_t c = 0; c <= m; ++c) {
            if (!both[c]) continue;
            const Mask pair = only_u & incomparable[c];
            if (pair.count() < 2) continue;
            for (size_t a = 0; a <= m; ++a)
                if (pair[a] && (pair & incomparable[a]).any()) return true;
        }
        return false;
    }

public:
    explicit Order(const vector<uint32_t>& family) : sets(family), m(sets.size()) {
        if (m >= capacity) throw length_error("no room for extension");
        for (size_t i = 0; i < m; ++i) relate(i, sets[i]);
        for (size_t u = 0; u < m; ++u)
            for (size_t v = 0; v < m; ++v)
                if (witness(u, v)) throw logic_error("base family contains N+");
    }

    bool creates_Nplus(uint32_t x) {
        relate(m, x);
        // Base freeness forces x to be a maximum or a minimum below u.
        for (size_t j = 0; j < m; ++j)
            if (witness(m, j) || witness(j, m)) return true;
        for (size_t u = 0; u < m; ++u) {
            if (!below[u][m]) continue;
            for (size_t v = 0; v < m; ++v)
                if (witness(u, v)) return true;
        }
        return false;
    }
};

bool verify(int r) {
    constexpr unsigned sizes[] = {26, 32, 38, 44, 53, 62, 71};
    const auto family = poset::build_family(3, r);
    const auto& F = family.sets;
    if (family.n != 12 + r || F.size() != sizes[r])
        throw logic_error("unexpected grid or family size");
    Order order(F);
    const uint32_t total = 1U << family.n;
    vector<bool> member(total);
    for (auto x : F) member.at(x) = true;
    uint32_t checked = 0, unsat = 0;
    for (uint32_t x = 0; x < total; ++x) {
        if (member[x]) continue;
        if (!order.creates_Nplus(x)) {
            if (++unsat == 1) cerr << "first unsaturated mask=" << x << '\n';
        }
        ++checked;
    }
    // Bind the exact final family to the reviewed masks in ci/contract.json.
    if (r == 6) {
        cout << "masks";
        for (auto x : F) cout << ' ' << x;
        cout << '\n';
    }
    cout << "k=3 r=" << r << " n=" << family.n << " size=" << F.size()
         << " formula=" << family.formula << " free=1 checked=" << checked
         << " unsat=" << unsat << '\n';
    if (checked != total - sizes[r]) throw runtime_error("incomplete outside coverage");
    return unsat == 0;
}

}  // namespace

int main(int argc, char**) {
    if (argc != 1) return 2;
    int completed = 0;
    for (int r = 0; r <= 6; ++r) {
        try {
            if (!verify(r)) return 1;
            ++completed;
        } catch (const exception& e) {
            cerr << "k=3 r=" << r << ": " << e.what() << '\n';
            return 1;
        }
    }
    if (completed != 7) {
        cerr << "incomplete case coverage\n";
        return 1;
    }
    return cout.flush() ? 0 : 1;
}
