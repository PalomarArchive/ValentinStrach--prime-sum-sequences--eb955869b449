/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PrimeSumDeviation.Density

/-!
# Applications to A128280 and A055265

Only the primality of the sums of neighbours is used, not that these sequences are permutations.
-/

@[expose] public section

open Finset Filter Topology

namespace PrimeSumDeviation

lemma nextPos_spec (p : List ℕ) :
    0 < nextPos p ∧ nextPos p ∉ p ∧ (p.getLastD 0 + nextPos p).Prime := by
  have h : ({m : ℕ | 0 < m ∧ m ∉ p ∧ (p.getLastD 0 + m).Prime}).Nonempty := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p.sum + p.getLastD 0 + 2)
    refine ⟨q - p.getLastD 0, by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rwa [show p.getLastD 0 + (q - p.getLastD 0) = q by omega]
  exact Nat.sInf_mem h

lemma next_spec (p : List ℕ) : next p ∉ p ∧ (p.getLastD 0 + next p).Prime := by
  have h := nextPos_spec p
  exact Nat.sInf_mem (s := {m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}) ⟨_, h.2⟩

/-- `a (n + 1)` is the least unused integer whose sum with `a n` is prime. -/
theorem a_succ (n : ℕ) :
    IsLeast {m : ℕ | m ∉ prefixA n ∧ (a n + m).Prime} (a (n + 1)) := by
  have e : a (n + 1) = next (prefixA n) := by
    unfold a; rw [prefixA, List.getLastD_concat]
  rw [e]
  exact ⟨next_spec _, fun m hm => Nat.sInf_le hm⟩

/-- `b (n + 1)` is the least unused positive integer whose sum with `b n` is prime. -/
theorem b_succ (n : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ prefixB n ∧ (b n + m).Prime} (b (n + 1)) := by
  have e : b (n + 1) = nextPos (prefixB n) := by
    unfold b; rw [prefixB, List.getLastD_concat]
  rw [e]
  exact ⟨nextPos_spec _, fun m hm => Nat.sInf_le hm⟩

lemma a_sum_prime (n : ℕ) : (a n + a (n + 1)).Prime := (a_succ n).1.2

lemma b_sum_prime (n : ℕ) : (b n + b (n + 1)).Prime := (b_succ n).1.2.2

/-- **A128280: the deviation from the index is unbounded.** -/
theorem A128280_deviation_unbounded (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((a n : ℤ) - n) :=
  deviation_unbounded a_sum_prime B N

/-- **A055265: the deviation from the index is unbounded** (index `m = n + 1`). -/
theorem A055265_deviation_unbounded (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ)) := by
  obtain ⟨n, hn, h⟩ := deviation_unbounded b_sum_prime (B + 1) N
  exact ⟨n, hn, by push_cast at h ⊢; omega⟩

/-- **A128280: for every `B`, the indices with `|a(n) − n| > B` have lower density
at least `1/2`.** -/
theorem A128280_far_lower_density (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤ (#{n ∈ range N | B < Int.natAbs ((a n : ℤ) - n)} : ℝ) :=
  far_lower_density a_sum_prime B hε

/-- **A055265: same statement** (indices `m = n + 1`, `1 ≤ m ≤ N`). -/
theorem A055265_far_lower_density (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤
        (#{n ∈ range N | B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ))} : ℝ) := by
  filter_upwards [far_lower_density_close b_sum_prime (B + 1) hε] with N h
  refine h.trans ?_
  have : #{n ∈ range N | ¬ Close b (B + 1) n} ≤
      #{n ∈ range N | B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ))} := by
    apply card_le_card
    intro n hn
    simp only [mem_filter, close_iff_natAbs, not_le] at hn ⊢
    refine ⟨hn.1, ?_⟩
    push_cast at hn ⊢; omega
  exact_mod_cast this

/-- **Close pairs have density zero for `B(N) = o(log N)`**, for A128280. -/
theorem A128280_close_pairs_density_zero (B : ℕ → ℕ)
    (hB : Tendsto (fun N : ℕ => (B N : ℝ) / Real.log N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (#{n ∈ range N | Close a (B N) n ∧ Close a (B N) (n + 1)} : ℝ) / N)
      atTop (𝓝 0) :=
  close_pairs_density_zero a_sum_prime B hB

end PrimeSumDeviation
