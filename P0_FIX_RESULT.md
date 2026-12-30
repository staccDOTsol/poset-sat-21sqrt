# P0 fix for the 71-member family

**Passed locally on 2026-12-30.** Both C++17 searches verified freeness and checked **262,073 of 262,073** outside sets at `k=3, r=6, n=18`. Every extension contained an induced copy. There were zero skips and zero unsaturated sets.

The audited base was `949d90ce27693282eef1f36da91b79d39917fc55`. The local changes are identified by [SHA256SUMS.txt](SHA256SUMS.txt). No push or hosted workflow run was performed.

## Defect and repair

I reproduced `free=1, unsat=SKIP` with exit 0 on the original `verify_18sqrt.cpp`. Its 64-bit family masks excluded the last case. The old `test_unsat.cpp` omitted an upper singleton and greedily enlarged a different family.

- [The shared builder](family.hpp) emits both lower deletions and all three nonempty upper additions for a two-extra block. I compared all 16 sorted families against the original primary builder. Every mask matched.
- [The primary search](verify_18sqrt.cpp) reserves 72 relation bits for the 71 members and one extension. [The second search](test_unsat.cpp) instead assigns labeled roles and checks the induced order in both directions. Both check base freeness before testing each outside set against the unchanged family.
- [The contract](ci/contract.json) fixes all 71 sorted masks. Their SHA-256 is `f85ab9c7d195cc3f2c0358fc08397fdbdbf3806329c7550ae749a4491dbb1fe0` using decimal masks, one per line with a final LF. An independent reconstruction from the block rules produced the same bytes.

## Coverage

| r | n | Family size | Primary outside checks | Second outside checks |
|---:|---:|---:|---:|---:|
| 0 | 12 | 26 | 4,070 | — |
| 1 | 13 | 32 | 8,160 | — |
| 2 | 14 | 38 | 16,346 | — |
| 3 | 15 | 44 | 32,724 | — |
| 4 | 16 | 53 | 65,483 | 65,483 |
| 5 | 17 | 62 | 131,010 | 131,010 |
| 6 | 18 | 71 | 262,073 | 262,073 |

The primary search covered 519,866 outside sets in total. The second search covers the three cases with two-extra blocks. The final count follows from `2^18 − (26 + 9 × 5) = 262073`.

[The larger-grid checker](verify_k4.cpp) verified freeness for all 16 families. At `k=4`, it tested 1,800 seeded outside draws, 244 lower and 210 upper boundary extensions. All passed. This is partial saturation evidence. The corrected count `6k + 8 + 6r + Σ b₂,p` gives 58 at `k=4, r=4`.

## Local gate

`python3 -I -B ci/verify.py` exited **0** on macOS arm64 with Python 3.14.8, Lean 4.37.1 and Apple Clang 21.0.0 as `g++`. The workflow and toolchain pin match the supplied templates. The verifier adds a source token ban. The reviewed contract checks full stdout, empty stderr and exit 0 for all three freshly compiled programs. The manifest covers every checkout file except itself and Git metadata and is checked before and after execution.

- Zero occurrences of `sorry`, `admit`, `native_decide`, `sorryAx` or singular `axiom` in either Lean source.
- Exact dependencies matched for 74 theorem records from [PosetSatNPlus.lean](PosetSatNPlus.lean) and five from [StatementLocks.lean](ci/StatementLocks.lean). Of 79 records, 32 use no axioms, 21 use only `propext`, 12 also use `Classical.choice` and 14 use all three including `Quot.sound`. No other axioms occurred.
- In disposable copies, both exhaustive programs returned 1 for a missing outside mask at `r=6`, an omitted final case, a forced witness failure, a missing member and a nonfree base. The larger-grid program rejected missing cases, draws, boundary patterns, a wrong formula and a forced witness failure. All three rejected unexpected arguments with exit 2.

Lean checks the induced predicate’s form, grid intersection, cross-partition incomparability and arithmetic bounds given counts. The [general proof](PROOF_21SQRT.md) supplies the distinct-set count, freeness and saturation. The C++ enumeration is finite computational evidence outside Lean.
