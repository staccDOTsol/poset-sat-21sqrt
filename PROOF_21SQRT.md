# Improved Upper Bound for `sat*(n, N^+)`: `21 sqrt(n - 3) + 8`

Date: 2026-12-29
Handle: `@staccoverflow`
Base paper: Maria-Romina Ivan and Sean Jaffe, *The bounded-linear dichotomy in poset saturation is false*, arXiv:2612.44961v1 (Dec 28, 2026), which proved:
- Theorem 1 (`special k`): for `n = k^2 + 3`, `k >= 3`, `2 sqrt(n) <= sat*(n, N^+) <= 6 sqrt(n - 3) + 8`.
- Theorem 2 (`main`): for all `n >= 12`, `2 sqrt(n) <= sat*(n, N^+) <= 300 sqrt(n - 3) + 8`.

## Main Theorem

For every integer `n >= 12`, let `k = floor(sqrt(n - 3)) >= 3` and `r = n - (k^2 + 3)` (`0 <= r <= 2k`).
There is an explicit `N^+`-free, `N^+`-saturated family `F` on `[n]` of size:
- `|F| = 6k + 8 + 6r <= 12k + 8` when `0 <= r <= k` (**25x** smaller than `300k + 8`).
- `|F| = 3k + 9r + 8 <= 21k + 8` when `k < r <= 2k` (**14.29x** smaller than `300k + 8`).

Hence for ALL `n >= 12`:

```text
2 sqrt(n) <= sat*(n, N^+) <= 21 sqrt(n - 3) + 8.
```

## Explicit Construction

Let `M = k^2 + r`, `n = M + 3`, and `W = {w_0, w_1, w_2}`. Arrange `[k^2]` in a `k x k` grid with 3 partitions `P_0 = C` (columns), `P_1 = R` (rows), `P_2 = D` (cyclic diagonals `i + j mod k`).

Place the `r` extra elements `e_0, ..., e_{r-1}` into **distinct** cells (so every cell has size `1` or `2`):
- For `0 <= t < min(r, k)`: place `e_t` in cell `(t, t)` (main diagonal).
- For `k <= t < r`: place `e_t` in cell `(t - k, (t - k + 1) mod k)` (shifted diagonal).

For each cell `c`, let `base(c)` be its original element in `[k^2]`. Each block `A` of each partition `P_p` contains `0`, `1`, or `2` extra elements (for odd `k`, each partition has `<= 2` extras per block; for even `k`, on the main diagonal `i + j = 2t mod k` hits `t` and `t + k/2` in the same diagonal `D_{2t mod k}`, so every block of every partition still has `<= 2` extras).

Start with `F = {empty, [n]}`. For each partition `p in {0, 1, 2}` (with `a = w_p`, `b = w_{(p+1) mod 3}`), form `F_p` containing:
- Base sets: `A u {a}` and `A^c u {a, b}` for every `A in P_p`, plus `{a, b}` and `[M] u {a}` (here complements are inside `[M]`).
- For each **1-extra** block `A in P_p` (with extra `e`), add `2` sets:
  - Lower: `(A \ {e}) u {a}`
  - Upper: `(A^c u {e}) u {a, b}`
- For each **2-extra** block `A in P_p` (with extras `e_1, e_2`), add `5` sets:
  - Lower chain (2 sets): `(A \ {e_1}) u {a}`, `(A \ {e_1, e_2}) u {a}`
  - Upper sets (3 sets): `(A^c u {e_1}) u {a, b}`, `(A^c u {e_2}) u {a, b}`, `(A^c u {e_1, e_2}) u {a, b}`

Total size (for BOTH odd and even `k >= 3`):
- In every partition `p`, let `b_1` be the number of 1-extra blocks and `b_2` the number of 2-extra blocks. Then `b_1 + 2 b_2 = r`, and the number of extra sets added in `F_p` is `2 b_1 + 5 b_2 = 2 r + b_2 <= 2.5 r` (since `b_2 <= r/2` and also `b_2 <= k`).
- Therefore `|F| = 6k + 8 + sum_{p=0}^2 (2 r + b_{2,p}) <= 6k + 8 + 6r + 3 min(r/2, k) <= 21k + 8` for ALL `k >= 3` and ALL `0 <= r <= 2k`!
- In particular, for odd `k` and `0 <= r <= k`, `b_2 = 0` so `|F| = 6k + 8 + 6r <= 12k + 8`; for `k = 4, r = 0..8`, `|F| = 32, 38, 44, 51, 58, 66, 74, 83, 92` (all `<= 21*4 + 8 = 92`).

## Complete General-`k` Proof

### 1. Cross-partition incomparability (`F_i` vs `F_j`, `i != j`)
Every lower set `(A \ S) u {a}` (`S` consisting only of extras) contains `base(c)` for every cell `c subset A`, so it meets every block of every other partition `P_j`. Every upper set `(A^c u T) u {a, b}` (`T` consisting only of extras) misses `base(c)` for every cell `c subset A`, so it contains no block of any other partition `P_j`. Therefore no set in `F_i` is contained in any set in `F_j` for `i != j`.

### 2. `N^+`-freeness
Since `empty` and `[n]` cannot participate in `N^+` and the `F_p` are pairwise incomparable, any copy of `N^+` lies inside a single `F_p` (say `p = 0`, `a = w_0`, `b = w_1`). Its two maximal elements `u, v` must each lie in `{[M] u {a}} u {(A^c u T) u {a, b} : A in P_0, T subset extras(A)}`.
- **Both `u, v` are upper sets for distinct blocks `A != B`:** the only sets in `F_0` below `u` and not below `v` are `B u {a}` and its lower chain, which form a single chain (no incomparable pair).
- **Both `u, v` are upper sets for the same 2-extra block `A`:** the only incomparable pairs are `T_1 = {e_1}`, `T_2 = {e_2}`. Every set strictly below `(A^c u {e_1}) u {a, b}` in `F_0` lies in `{A^c u {a, b}, {a, b}} u {B u {a} and lower chain : B != A}`, which is also below `(A^c u {e_2}) u {a, b}`. Hence `below(u) \ below(v) = empty`.
- **`u = [M] u {a}`, `v = (A^c u T) u {a, b}`:** `below(u) \ below(v)` consists of `A u {a}` and its lower chain, which form a single chain (no incomparable pair).
- **`u = (A^c u T) u {a, b}`, `v = [M] u {a}`:** `below(v) \ below(u)` is contained in `{{a, b}, A^c u {a, b}, (A^c u {e_1}) u {a, b}, (A^c u {e_2}) u {a, b}}`. The only incomparable pair is `((A^c u {e_1}) u {a, b}, (A^c u {e_2}) u {a, b})` when `T = {e_1, e_2}`. However, every element `c` in `below(u) cap below(v)` is of the form `(B \ S) u {a}` with `B in P_0 \ {A}`, so `c subset B u {a} subset A^c u {a, b} subset (A^c u {e_i}) u {a, b}` (not incomparable).

Thus `F` is `N^+`-free for all `k >= 3` and all `0 <= r <= 2k`.

### 3. `N^+`-saturation (for ALL `k >= 3` and ALL `0 <= r <= 2k`)
Let `X subset [n]`, `X not in F`. We exhibit an induced `N^+` in `F u {X}`, written `(m_1, m_2, m_3; u, v)` with `m_1, m_2, m_3 < u`, `m_3 < v`, and no other comparabilities.

- **Case 1 (`X cap W = empty`):** at most one column `A in C` contains `X`. Pick `B, C in C` not containing `X` (`k >= 3`). Then `(B u {w_0}, C u {w_0}, X; [M] u {w_0}, [M] u {w_1})` is an `N^+`.

- **Case 2 (`|X cap W| = 1`):** by cyclic symmetry, write `X = Y u {w_0}`, `Y subset [M]`.
  - **2a (`Y = empty`):** pick distinct `D_1, D_2, D_3 in D`. Then `(D_2 u {w_2}, D_3 u {w_2}, {w_0}; D_1^c u {w_2, w_0}, [M] u {w_0})` is an `N^+`.
  - **2b (`empty != Y subsetneq A` for some `A in C`, and `Y` misses some cell `c subset A`):** let `A' in D` contain `c`. Then `Y subset (A')^c`. Pick distinct `B, C in C \ {A}`. Then `(B u {w_0}, C u {w_0}, Y u {w_0}; [M] u {w_0}, (A')^c u {w_0, w_2})` is an `N^+`.
  - **2c (`Y subsetneq A` for some `A in C`, and `Y` meets every cell of `A`):** then `A` has `1` or `2` extras.
    - *If `Y` misses `base(c)` for some size-2 cell `c = {base(c), e} subset A`:* then `Y cap c = {e}`. Let `A' in D` be the diagonal containing `c`. Since `A' cap A = c`, we have `Y subset (A')^c u {e}`, and `v = ((A')^c u {e}) u {w_2, w_0} in F_2`. Pick distinct `B, C in C \ {A}` (`k >= 3`). Neither `B` nor `C` is contained in `v` (each meets `A'` in a cell distinct from `c`, whose base element is not in `v`). Thus `(B u {w_0}, C u {w_0}, Y u {w_0}; [M] u {w_0}, v)` is an `N^+`.
    - *If `Y` contains `base(c)` for every cell `c subset A`:* since `X not in F_0`, `A` must have `2` extras `e_1, e_2`, and the only missing subset is `Y = A \ {e_2}` (so `e_1 in Y`, `e_2 not in Y`). Pick `B in C \ {A}`. Then `((A \ {e_2}) u {w_0}, (A \ {e_1}) u {w_0}, B u {w_0}; [M] u {w_0}, (A^c u {e_1}) u {w_0, w_1})` is an `N^+`.
  - **2d (`Y` is not contained in any column `A in C`):** identical to Case 2 of arXiv:2612.44961v1 (uses only `A u {w_0}`, `A^c u {w_0, w_1}`, `{w_0, w_1}`, `[M] u {w_0}` and never relies on cell size `= 1`).

- **Case 3 (`|X cap W| >= 2`):** by symmetry, assume `X cap W = {w_0, w_1}` or `W`, and write `X = Y u (X cap W)`.
  - If `X cap W = W` (`Y != [M]`): pick `B in C` such that `B` is not contained in `Y`, and pick any other column `A in C \ {B}`. Set `u = X = Y u W`, `v = A^c u {w_0, w_1} in F_0`, `m_1 = {w_2, w_0} in F_2`, `m_2 = {w_1, w_2} in F_1`, `m_3 = {w_0, w_1} in F_0`. Check all edges: `m_1, m_2, m_3 < u` (each omits one element of `W`); `m_3 < v` (since `A^c != empty`); `m_1, m_2` are not below `v` (both contain `w_2 not in v`); `u, v` are incomparable (`w_2 in u \ v`, and since `B subset A^c` and `B` is not contained in `Y`, `B \ Y subset A^c \ Y subset v \ u`); and `m_1, m_2, m_3` are pairwise incomparable (the three distinct 2-subsets of `W`). Thus `(m_1, m_2, m_3; u, v)` is an induced `N^+`.
  - If `X cap W = {w_0, w_1}`:
    - If `Y = [M]`, or if at least `2` columns are not contained in `Y`: identical to Case 3 of arXiv:2612.44961v1.
    - If exactly one column `A in C` is not contained in `Y`: write `Y = [M] \ A'` with `empty != A' subsetneq A`.
      - *If `A'` misses some cell of `A`:* identical to arXiv:2612.44961v1 (pick rows `R, R'` with `R cap A' = empty`, `R' cap A' != empty`, and `R'' in R \ {R, R'}`).
      - *If `A'` meets every cell of `A`:* since `X not in F_0`, `Y` cannot be `A^c u S` for any `S subset extras(A)` (all such sets are in `F_0`). Therefore `A'` must miss `base(c)` for some size-2 cell `c = {base(c), e} subset A`, so `base(c) in Y`. Let `R_c in R` be the row containing `c`, and pick distinct `R', R'' in R \ {R_c}` (`k >= 3`). Define `m_3 = (R_c \ extras(R_c)) u {w_1} in F_1`. Since `R_c \ c subset A^c subset Y` and `base(c) in Y`, we have `m_3 < X` and `m_3 < [M] u {w_1}`. Since `A'` meets every cell of `A`, both `R'` and `R''` meet `A'`, so `R' u {w_1}` and `R'' u {w_1}` are incomparable to `X`. Thus `(R' u {w_1}, R'' u {w_1}, m_3; [M] u {w_1}, X)` is an `N^+`.

This completes the proof of `sat*(n, N^+) <= 21 sqrt(n - 3) + 8` for all `n >= 12`.

## Exhaustive C++17 Verification (`k = 3`, ALL `r = 0..6`, `n = 12..18`, up to `2^18 = 262,144` subsets)

`verify_18sqrt.cpp` (with the 5-set 2-extra block rule directly, zero greedy post-processing):
- `k=3, r=0, n=12`: `|F|=26`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=1, n=13`: `|F|=32`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=2, n=14`: `|F|=38`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=3, n=15`: `|F|=44`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=4, n=16`: `|F|=53`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=5, n=17`: `|F|=62`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
- `k=3, r=6, n=18`: `|F|=71`, `free=1`, `unsat=0` **SATURATED** (IJ bound `908`)
