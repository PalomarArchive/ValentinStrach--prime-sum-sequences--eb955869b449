/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Definitions: closeness to the index, and the sequences A128280 and A055265
-/

@[expose] public section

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

end PrimeSumDeviation
