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

By placing the $r = n - (k^2 + 3)$ ($0 \le r \le 2k$) extra elements into **distinct** cells on the main and shifted diagonals (so every cell has size $1$ or $2$ and every column, row, and diagonal contains at most $2$ extras) and adding explicit 2-set (1-extra block) and 5-set (2-extra block) extensions to each $\mathcal{F}_p$, we eliminate the $6 \cdot 49 k = 294 k$ greedy blowup and improve Theorem 2 from $300\sqrt{n-3} + 8$ to **$21\sqrt{n-3} + 8$** (leading coefficient $21$, or $12$ for odd $k$ with $0 \le r \le k$).

## Verification

**All 262,073 outside sets passed** for the 71-member family at $k=3$, $r=6$, $n=18$. Two separate searches verified this same family without greedy additions. The previous primary checker skipped saturation at this size.

From the checkout root, with Python 3, Lean 4.37.1 via Elan, a C++17 `g++` and `shasum` available, run

```bash
python3 -I -B ci/verify.py
```

The gate builds in a temporary directory and checks every checkout file against `SHA256SUMS.txt` before and after the run, excluding Git metadata and the manifest itself. Keep local binaries and logs outside the checkout. The [reviewed contract](ci/contract.json) fixes each theorem’s exact axiom dependencies, all 71 final masks and every companion’s full output. A skipped case, incomplete count, failed witness or unexpected output fails verification.

| Evidence | Scope |
|---|---|
| [Mathematical proof](PROOF_21SQRT.md) | Construction, size, freeness and saturation for all $k\ge3$, $0\le r\le2k$. The lower bound comes from Ivan and Jaffe. |
| [Lean](PosetSatNPlus.lean) and [statement checks](ci/StatementLocks.lean) | Grid intersection, cross-partition incomparability for arbitrary allowed extra predicates, and arithmetic bounds given the block counts. Lean defines the induced predicate. The link to the emitted family and the general freeness and saturation arguments are in the prose. |
| [Primary checker](verify_18sqrt.cpp) | Freeness and all 519,866 outside sets for $k=3$, $r=0,\ldots,6$. |
| [Second checker](test_unsat.cpp) | Freeness and a separate exhaustive search by labeled embeddings for $k=3$, $r=4,5,6$. |
| [Larger grids](verify_k4.cpp) | Freeness for $k=3,4$. For $k=4$, 1,800 seeded and 454 boundary checks across $r=0,\ldots,8$. Saturation coverage is partial. |

All three C++17 programs use [the same construction](family.hpp). See [the local verification report](P0_FIX_RESULT.md) for counts and provenance.

## License

MIT License. See `LICENSE`.
