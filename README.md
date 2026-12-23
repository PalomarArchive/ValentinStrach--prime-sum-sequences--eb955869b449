# Greedy prime-sum sequences: A055265 is a permutation, and the deviation from the index is unbounded

Let **A128280** be the sequence a(0) = 0, a(n) = the least nonnegative integer not used so far such that a(n−1) + a(n) is prime, and **A055265** the same rule on positive integers, started at b(1) = 1.

- A128280: 0, 2, 1, 4, 3, 8, 5, 6, 7, 10, 9, 14, 15, 16, 13, 18, 11, 12, 17, 20, …
- A055265: 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 13, 16, 15, 14, 17, 12, 11, 18, 19, 22, …

A Lean proof that A128280 is a permutation of the nonnegative integers was accepted on Left to Solve on 23 December 2026 (Takagi-Keen, with Codex; files in [`upstream/`](upstream/)). This repository adds:

## Results and how each one is supported

| Statement | Support |
|---|---|
| **Theorem 1.** a(n) = f(b(n)) for n ≥ 1, where f swaps 1↔2, 3↔4, …; hence A055265 is a permutation of the positive integers (question of D. Kamenetsky, OEIS, 2009) | proof, **Lean** (`PrimeSums.A055265.main`); relies on the upstream proof for A128280, which has not been refereed |
| **Theorem 2.** For every sequence u : ℕ → ℕ with u(n) + u(n+1) prime for all n, the deviation \|u(n) − n\| is unbounded; explicit witnesses near M!/2 for M ≥ 4B + 3 | proof, **Lean** (`deviation_unbounded`, `factorial_witness`) |
| **Theorem 3.** Same hypothesis: #{n < N : \|u(n) − n\| ≤ B and \|u(n+1) − n − 1\| ≤ B} ≤ (2B+1) π(2N+2B); these pairs have density zero, also for B = B(N) = o(log N); for fixed B the indices with \|u(n) − n\| > B have lower density at least 1/2 | proof, **Lean** (`card_close_pairs`, `close_pairs_density_zero`, `far_lower_density`), using Chebyshev's bound from Mathlib |
| Theorems 2 and 3 for A128280 and A055265 | **Lean** (`A128280_deviation_unbounded`, `A055265_deviation_unbounded`, `A128280_far_lower_density`, `A055265_far_lower_density`, `A128280_close_pairs_density_zero`) |
| **Proposition 4.** max_{n ≤ N} \|a(n) − n\| ≫ log N · log log N · log log log log N / log log log N | proof on paper from the large prime gaps of Ford, Green, Konyagin, Maynard and Tao; the gap-to-deviation step is the Lean lemma `gap_lemma`, the prime-gap theorem is not formalised |
| Up to N = 10^8: max \|a(n) − n\| = 291, about 0.8 (log N)²; \|a(n) − n\| = 1 for 7.0 % of the indices; 24 153 complete prefixes | computation (`code/`, outputs in `outputs/`); two separately written programs agree on the first 10^6 terms through Theorem 1 (`outputs/check_hasler_1e6.txt`) |

**Open:** the growth of D(N) = max_{n ≤ N} \|a(n) − n\|. Is it O((log N)²), as the data and a Cramér-type heuristic suggest? To our knowledge no upper bound is proved, not even a(n) ~ n. Is {n : \|a(n) − n\| ≤ B} of density zero for each fixed B? Are there infinitely many n with \|a(n) − n\| = 1, or infinitely many complete prefixes?

To our knowledge Theorems 1 to 3 had not been written down for these sequences; see [PRIOR_WORK.md](PRIOR_WORK.md). Theorems 2 and 3 are elementary. **This work has not been peer reviewed, and no mathematician has reviewed it yet.**

## Contents

- [`paper/`](paper/): the note (LaTeX source and PDF).
- [`PrimeSums/`](PrimeSums/): our Lean files. `A055265.lean` (Theorem 1), `Deviation.lean` (Theorem 2, counting for Theorem 3), `DeviationDensity.lean` (densities), `Applications.lean` (the two sequences, `#print axioms`).
- [`upstream/`](upstream/): the statement and proof files of Left to Solve for A128280, copied unmodified from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) at commit `2012f4ce5cb9bd7a79fcd922700220e07f7ee5b5` (Apache-2.0). SHA-256: statement `229a65a7…bc63afadd7`, proof `47c3a2ee…5335484c4258dffe0d76fb7481af38304ee` (full hashes in [NOTICE](NOTICE)).
- [`code/`](code/): `a128.c` (A128280, fast), `b055.c` (A055265, naive and independent), `check_hasler.py` (compares them through Theorem 1), `stats.py` (statistics of the table), `prefixes.py` (complete prefixes).
- [`outputs/`](outputs/): `stats_1e8.txt`, `complete_prefixes_1e8.txt` (lines `k n`).

## Reproduce

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lakefile.toml` and `lake-manifest.json`):

```sh
lake exe cache get
lake build                       # PrimeSums and the upstream proof
lake env lean PrimeSums/Applications.lean   # prints the axioms
```

Every statement depends only on `propext`, `Classical.choice` and `Quot.sound`. The upstream statement file states the challenge `OMA.S_oeis_a128280.main` with `sorry`, as every Left to Solve statement does (one build warning); it is never used, and the proof is the separate theorem `OMA.solution` of `upstream/Proof.lean`. No other `sorry`, and no `axiom`, `native_decide`, `extern`, `implemented_by` or `unsafe`, in any file.

Computations (about 20 s and 3 GB of memory for N = 10^8):

```sh
cd code && gcc -O2 -o a128 a128.c && gcc -O2 -o b055 b055.c
./a128 100000000 && python3 stats.py && python3 prefixes.py
./a128 1000000 && ./b055 1000000 && python3 check_hasler.py   # b055 takes a few minutes
```

## Contributions and use of AI

The Lean formalisation of Theorems 1 to 3 and of the applications, the computations and the text are by Claude (Anthropic, Claude Opus 5.5). The argument of Theorems 2 and 3 and of Proposition 4 is due to Codex (OpenAI, model version not recorded), and was checked by Claude and in Lean. Valentin Strach chose the problems, directed the work and decided what to verify and publish. The proof that A128280 is a permutation is by Takagi-Keen with Codex (Left to Solve) and builds on the work credited in `upstream/Proof.lean`.

Page in French with an interactive explorer: https://progresser-en-maths.com/suite-sommes-premieres/

## License

Our files: Apache-2.0 ([LICENSE](LICENSE)). Files in `upstream/`: Apache-2.0, copyright their authors, see [NOTICE](NOTICE).
