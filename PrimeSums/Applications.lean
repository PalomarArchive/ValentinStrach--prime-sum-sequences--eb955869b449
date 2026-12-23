import Mathlib
import PrimeSums.DeviationDensity

/-!
# Applications to A128280 and A055265

`OMA.S_oeis_a128280.a n` = A128280(n) (offset 0); `PrimeSums.A055265.b n` = A055265(n + 1).
These results use only the rule "the sum of two consecutive terms is prime",
neither the greedy rule nor bijectivity.
-/

open Finset Filter Topology

namespace PrimeSums.Deviation

open OMA.S_oeis_a128280 PrimeSums.A055265

lemma b_sum_prime (n : ℕ) : (b n + b (n + 1)).Prime := (b_succ_spec n).2.2

lemma a_sum_prime (n : ℕ) : (a n + a (n + 1)).Prime := by
  cases n with
  | zero =>
    rw [a_eq 0]
    have h0 : a 0 = 0 := rfl
    have hb : b 0 = 1 := rfl
    rw [h0, hb]; decide
  | succ n =>
    rw [a_eq n, a_eq (n + 1)]
    have hp := b_sum_prime n
    have hne : b n ≠ b (n + 1) := fun h => by
      have := b_injective h; omega
    have h1 := b_pos n
    have h2 := b_pos (n + 1)
    have hodd : (b n + b (n + 1)) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rwa [f_add h1 h2 hodd]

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
      (1 / 2 - ε) * N ≤ (#{n ∈ range N | B < Int.natAbs ((a n : ℤ) - n)} : ℝ) := by
  filter_upwards [far_lower_density a_sum_prime B hε] with N h
  refine h.trans (le_of_eq ?_)
  congr 2
  ext n
  simp only [mem_filter, close_iff_natAbs, not_le]

/-- **A055265: same statement** (indices `m = n + 1`, `1 ≤ m ≤ N`). -/
theorem A055265_far_lower_density (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤
        (#{n ∈ range N | B < Int.natAbs ((b n : ℤ) - (n + 1 : ℕ))} : ℝ) := by
  filter_upwards [far_lower_density b_sum_prime (B + 1) hε] with N h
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

end PrimeSums.Deviation

#print axioms PrimeSums.Deviation.deviation_unbounded
#print axioms PrimeSums.Deviation.factorial_witness
#print axioms PrimeSums.Deviation.close_pairs_density_zero
#print axioms PrimeSums.Deviation.A128280_deviation_unbounded
#print axioms PrimeSums.Deviation.A055265_deviation_unbounded
#print axioms PrimeSums.Deviation.A128280_far_lower_density
#print axioms PrimeSums.Deviation.A055265_far_lower_density
#print axioms PrimeSums.Deviation.A128280_close_pairs_density_zero
