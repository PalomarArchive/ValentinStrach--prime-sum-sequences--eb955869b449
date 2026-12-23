/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Sequences whose neighbouring sums are prime: distance to the index

Let `u : ℕ → ℕ` be any sequence such that `u n + u (n + 1)` is prime for every `n`. No other
hypothesis is made: `u` need not be greedy, injective or surjective. How far is `u n` from `n`?

* `deviation_unbounded`: `|u n - n|` is unbounded, and every bound is exceeded at arbitrarily
  large indices;
* `factorial_witness`: explicit indices, near `M! / 2`, where a given bound is exceeded;
* `close_pairs_density_zero`: the indices `n` such that both `n` and `n + 1` are within `B N` of
  their terms have density zero, as long as `B N = o(log N)`;
* `far_lower_density`: for every fixed `B`, the indices with `|u n - n| > B` have lower density at
  least `1/2`.

Two examples from the OEIS are the greedy sequences A128280 (`a`, from `0`) and A055265 (`b`, from
`1`), where each term is the least unused integer whose sum with the previous term is prime. The
last four theorems state the results for them; `a_succ` and `b_succ` pin down their definitions.
It is known that A055265 is a permutation of the positive integers (B. L. Koch, 2026) and that
A128280 is a permutation of the nonnegative integers; this is neither used nor proved here.
The true growth of the deviation is not settled here.
-/

@[expose] public section

open Finset Filter Topology

namespace PrimeSumDeviation

/-- `u n` is at distance at most `B` from its index `n`. -/
def Close (u : ℕ → ℕ) (B n : ℕ) : Prop := u n ≤ n + B ∧ n ≤ u n + B

instance (u : ℕ → ℕ) (B n : ℕ) : Decidable (Close u B n) :=
  inferInstanceAs (Decidable (u n ≤ n + B ∧ n ≤ u n + B))

/-- The least nonnegative integer not in the list `p` whose sum with the last term of `p` is
prime. Such an integer exists, since there are infinitely many primes. -/
noncomputable def next (p : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}

/-- The same rule among positive integers. -/
noncomputable def nextPos (p : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ p ∧ (p.getLastD 0 + m).Prime}

/-- The terms `A128280(0), ..., A128280(n)`. -/
noncomputable def prefixA : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => prefixA n ++ [next (prefixA n)]

/-- `a n = A128280(n)`. -/
noncomputable def a (n : ℕ) : ℕ := (prefixA n).getLastD 0

/-- The terms `A055265(1), ..., A055265(n + 1)`. -/
noncomputable def prefixB : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => prefixB n ++ [nextPos (prefixB n)]

/-- `b n = A055265(n + 1)`: the OEIS indexes this sequence from `1`. -/
noncomputable def b (n : ℕ) : ℕ := (prefixB n).getLastD 0

/-- `a (n + 1)` is the least unused integer whose sum with `a n` is prime. -/
theorem a_succ (n : ℕ) :
    IsLeast {m : ℕ | m ∉ prefixA n ∧ (a n + m).Prime} (a (n + 1)) := by sorry

/-- `b (n + 1)` is the least unused positive integer whose sum with `b n` is prime. -/
theorem b_succ (n : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ prefixB n ∧ (b n + m).Prime} (b (n + 1)) := by sorry

variable {u : ℕ → ℕ}

/-- **The deviation from the index is unbounded**, at arbitrarily large indices. -/
theorem deviation_unbounded (hu : ∀ n, (u n + u (n + 1)).Prime) (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((u n : ℤ) - n) := by sorry

/-- Explicit witnesses: for `M ≥ 4 B + 3`, one of the indices `M! / 2 + B + 1` and
`M! / 2 + B + 2` is at distance more than `B` from its term. -/
theorem factorial_witness (hu : ∀ n, (u n + u (n + 1)).Prime) {B M : ℕ}
    (hM : 4 * B + 3 ≤ M) :
    ¬ (Close u B (M.factorial / 2 + B + 1) ∧ Close u B (M.factorial / 2 + B + 2)) := by sorry

/-- **Close pairs have density zero** when `B N / log N → 0`, in particular for a constant `B`. -/
theorem close_pairs_density_zero (hu : ∀ n, (u n + u (n + 1)).Prime) (B : ℕ → ℕ)
    (hB : Tendsto (fun N : ℕ => (B N : ℝ) / Real.log N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (#{n ∈ range N | Close u (B N) n ∧ Close u (B N) (n + 1)} : ℝ) / N)
      atTop (𝓝 0) := by sorry

/-- **Far indices have lower density at least `1/2`**, for every fixed `B`. -/
theorem far_lower_density (hu : ∀ n, (u n + u (n + 1)).Prime) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤ (#{n ∈ range N | B < Int.natAbs ((u n : ℤ) - n)} : ℝ) := by sorry

/-- A128280: the deviation from the index is unbounded. -/
theorem A128280_deviation_unbounded (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((a n : ℤ) - n) := by sorry

/-- A055265: the deviation from the index is unbounded (OEIS index `n + 1`). -/
theorem A055265_deviation_unbounded (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ)) := by sorry

/-- A128280: the indices with deviation more than `B` have lower density at least `1/2`. -/
theorem A128280_far_lower_density (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤ (#{n ∈ range N | B < Int.natAbs ((a n : ℤ) - n)} : ℝ) := by sorry

/-- A055265: the same statement, for the OEIS indices `n + 1` with `n < N`. -/
theorem A055265_far_lower_density (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤
        (#{n ∈ range N | B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ))} : ℝ) := by sorry

end PrimeSumDeviation
