# Sequences with prime neighbouring sums: the deviation from the index is unbounded

This is the `palomar` branch of [prime-sum-sequences](https://github.com/ValentinStrach/prime-sum-sequences): a self-contained Lean 4 project for Theorems 2 and 3 of the note, in the layout required by the Palomar registry. The [`main`](https://github.com/ValentinStrach/prime-sum-sequences/tree/main) branch holds the full work, archived on Zenodo ([doi:10.5281/zenodo.25569242](https://doi.org/10.5281/zenodo.25569242)); the preprint is on [alphaXiv](https://www.alphaxiv.org/abs/2612.prime-sum-sequences) (not peer reviewed).

Let u be any sequence of nonnegative integers such that u(n) + u(n+1) is prime for every n. Nothing else is assumed: u need not be greedy, injective or surjective.

| Statement | Lean (`PrimeSumDeviation`) |
|---|---|
| \|u(n) − n\| is unbounded, at arbitrarily large indices | `deviation_unbounded` |
| Explicit witnesses: for M ≥ 4B + 3, one of the indices M!/2 + B + 1, M!/2 + B + 2 has deviation more than B | `factorial_witness` |
| If B(N) = o(log N), the indices n < N such that n and n + 1 are both within B(N) of their terms have density zero | `close_pairs_density_zero` |
| For every fixed B, the indices with \|u(n) − n\| > B have lower density at least 1/2 | `far_lower_density` |
| Unboundedness and lower density for OEIS A128280 and A055265 | `A128280_…`, `A055265_…` |

**Why it is true.** If u(n) and u(n+1) are both within B of their indices, the prime u(n) + u(n+1) lies within 2B of 2n + 1. A prime-free interval of length 4B, such as one just after M!, therefore forces a deviation larger than B. Counting the primes with Chebyshev's bound shows that such pairs are rare.

**Known, not ours, and not used here.** A055265 is a permutation of the positive integers and A128280 of the nonnegative integers: B. L. Koch ([doi:10.5281/zenodo.25009749](https://doi.org/10.5281/zenodo.25009749)), see [PRIOR_WORK.md](PRIOR_WORK.md) for the other proofs. To our knowledge the statements above had not been written down for these sequences; they are elementary, and priority is not claimed.

**Not settled.** The true growth of max |a(n) − n|, for n ≤ N: computations up to 10^8 suggest about 0.8 (log N)², and no upper bound is proved here.

## Files

- `Challenge.lean`: the definitions and the ten statements, without proofs.
- `Solution.lean`, `PrimeSumDeviation/`: the proofs. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `paper/`: the note. `code/`, `outputs/`: programs and results of the computations, not used in the proofs.

```sh
lake exe cache get
lake build
```

`Challenge.lean` states every theorem with `sorry`, as the comparison requires; there is no other `sorry`.

## Contributions and use of AI

The informal argument is due to Codex (OpenAI, GPT-6.3 Astra). Claude Opus 5.5 (Anthropic) checked it and wrote the Lean proofs, the programs and the note; Claude Opus 5.6 prepared this branch. Valentin Strach chose the problems and directed the work. No mathematician has reviewed this work yet, and it has not been peer reviewed.

License: Apache-2.0.
