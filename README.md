> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# poset-sat-21sqrt

Improved explicit upper bound for the induced saturation number of the 5-point poset $\mathcal{N}^+$ (the camel):

$$2\sqrt{n} \le \operatorname{sat}^*(n, \mathcal{N}^+) \le 21\sqrt{n - 3} + 8 \qquad \text{for all } n \ge 12$$

and for odd $k = \lfloor\sqrt{n-3}\rfloor$ with $k^2 + 3 \le n \le k^2 + k + 3$:

$$\operatorname{sat}^*(n, \mathcal{N}^+) \le 12\sqrt{n - 3} + 8.$$

Author: `@staccoverflow`

## Attribution and Improvement

This work builds directly on Maria-Romina Ivan and Sean Jaffe, *The bounded-linear dichotomy in poset saturation is false* (`arXiv:2612.44961v1`, December 28, 2026), which disproved the bounded-vs-linear dichotomy in poset saturation by exhibiting the 5-point poset $\mathcal{N}^+$ and proving:

- Theorem 1 (`special k`): for $n = k^2 + 3$ ($k \ge 3$), $2\sqrt{n} \le \operatorname{sat}^*(n, \mathcal{N}^+) \le 6\sqrt{n - 3} + 8$.
- Theorem 2 (`main`): for all $n \ge 12$, $2\sqrt{n} \le \operatorname{sat}^*(n, \mathcal{N}^+) \le 300\sqrt{n - 3} + 8$.

By placing the $r = n - (k^2 + 3)$ ($0 \le r \le 2k$) extra elements into **distinct** cells on the main and shifted diagonals (so every cell has size $1$ or $2$ and every column, row, and diagonal contains at most $2$ extras) and adding explicit 2-set (1-extra block) and 5-set (2-extra block) extensions to each $\mathcal{F}_p$, we eliminate the $6 \cdot 49 k = 294 k$ greedy blowup and improve Theorem 2 from $300\sqrt{n-3} + 8$ to **$21\sqrt{n-3} + 8$** (**14.29x** improvement for all $n \ge 12$; **25x** for odd $k$ with $0 \le r \le k$).

## Contents

- `PROOF_21SQRT.md`: complete explicit construction, exact even/odd-$k$ size accounting, cross-partition incomparability, `N^+`-freeness proof, and full general-$k$ saturation proof (Cases 1, 2a-2d, 3).
- `verify_18sqrt.cpp`: C++17 exhaustive verifier for $k = 3$, $r = 0..6$ ($n = 12..18$, exact 5-set 2-extra rule).
- `verify_k4.cpp`: C++17 verifier for $k = 4$, $r = 0..8$ ($n = 19..27$) checking `N^+`-freeness and all targeted Case 2c / Case 3 boundary sets.
- `test_unsat.cpp`: C++17 full $2^n$ saturation checker for $k = 3$, $r = 4..6$ (up to $2^{18} = 262{,}144$ subsets).
- `PosetSatNPlus.lean`: standalone zero-Mathlib Lean `4.37.1` companion file (`import Init` only, zero `sorry`, zero `native_decide`) formally proving `blocks_intersect`, `cross_partition_not_sub`, `family_size_le_21k_add_8`, and `family_size_le_12k_add_8` (`4/4` strictly `[propext, Classical.choice, Quot.sound]`).
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.

## Reproducing the Verification

```bash
clang++ -O3 -std=c++17 verify_18sqrt.cpp -o verify_18sqrt && ./verify_18sqrt
clang++ -O3 -std=c++17 verify_k4.cpp -o verify_k4 && ./verify_k4
clang++ -O3 -std=c++17 test_unsat.cpp -o test_unsat && ./test_unsat
```

## Scope Notes

- `PROOF_21SQRT.md` gives a complete human-readable proof for all $n \ge 12$ ($k \ge 3$, $0 \le r \le 2k$), relying on `arXiv:2612.44961v1` only for the standard $2\sqrt{n}$ UCTP lower bound and the unchanged Cases 2d / 3 base subcases.
- The C++17 programs exhaustively verify $k = 3$, $r = 0..6$ ($n = 12..18$) and check `N^+`-freeness + boundary cases for $k = 4$, $r = 0..8$ ($n = 19..27$).
- `PosetSatNPlus.lean` defines `IsNPlus` and `IsNPlusFree` and formally proves grid-partition intersection, cross-partition incomparability, and the exact cardinality bounds `<= 21k + 8` (universal) and `<= 12k + 8` (`r <= k`, no 2-extra blocks); the full `N^+`-freeness and saturation proofs live in `PROOF_21SQRT.md`.

## License

MIT License. See `LICENSE`.
