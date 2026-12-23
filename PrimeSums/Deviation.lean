import Mathlib
import PrimeSums.A055265

/-!
# Deviation from the index in a sequence with prime consecutive sums

For every sequence `u : ℕ → ℕ` such that `u n + u (n+1)` is prime for every `n`,
the deviation `|u n - n|` is unbounded, and for every bound `B` the indices where it
exceeds `B` have lower density at least `1/2` (see `DeviationDensity`).
Applications to A128280 and A055265 are in `Applications`.
-/

open Finset Filter Topology

namespace PrimeSums.Deviation

/-- `u n` is at distance at most `B` from its index `n`. -/
def Close (u : ℕ → ℕ) (B n : ℕ) : Prop := u n ≤ n + B ∧ n ≤ u n + B

instance (u : ℕ → ℕ) (B n : ℕ) : Decidable (Close u B n) := by
  unfold Close; infer_instance

lemma close_iff_natAbs (u : ℕ → ℕ) (B n : ℕ) :
    Close u B n ↔ Int.natAbs ((u n : ℤ) - n) ≤ B := by
  unfold Close; omega

variable {u : ℕ → ℕ}

/-- If two consecutive indices are close, the prime sum lies in
`[2n+1-2B, 2n+1+2B]`. -/
lemma sum_bounds {B n : ℕ} (h0 : Close u B n) (h1 : Close u B (n + 1)) :
    2 * n + 1 ≤ u n + u (n + 1) + 2 * B ∧ u n + u (n + 1) ≤ 2 * n + 1 + 2 * B := by
  unfold Close at h0 h1; omega

/-- Prime-free interval lemma: if no integer of `[a, a + 4B]` is prime
(`a` odd), then one of the indices `n`, `n+1` with `2n+1 = a + 2B` is not close. -/
theorem gap_lemma (hu : ∀ n, (u n + u (n + 1)).Prime) {a B : ℕ} (ha : a % 2 = 1)
    (hcomp : ∀ j, a ≤ j → j ≤ a + 4 * B → ¬ j.Prime) :
    ¬ (Close u B ((a + 2 * B) / 2) ∧ Close u B ((a + 2 * B) / 2 + 1)) := by
  rintro ⟨h0, h1⟩
  have := sum_bounds h0 h1
  exact hcomp (u ((a + 2 * B) / 2) + u ((a + 2 * B) / 2 + 1)) (by omega) (by omega) (hu _)

/-- The integers `M! + j`, `2 ≤ j ≤ M`, are composite. -/
lemma factorial_add_composite {M j : ℕ} (hj : 2 ≤ j) (hjM : j ≤ M) :
    ¬ (M.factorial + j).Prime := by
  intro hp
  have hd : j ∣ M.factorial + j :=
    (Nat.dvd_add_right (Nat.dvd_factorial (by omega) hjM)).2 dvd_rfl
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · omega
  · have := Nat.factorial_pos M; omega

lemma factorial_even {M : ℕ} (hM : 2 ≤ M) : M.factorial % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by norm_num) hM)

/-- Explicit witnesses: for `M ≥ 4B + 3`, one of the indices `M!/2 + B + 1`,
`M!/2 + B + 2` is at distance more than `B` from its term. -/
theorem factorial_witness (hu : ∀ n, (u n + u (n + 1)).Prime) {B M : ℕ}
    (hM : 4 * B + 3 ≤ M) :
    ¬ (Close u B (M.factorial / 2 + B + 1) ∧ Close u B (M.factorial / 2 + B + 2)) := by
  have hpair := factorial_even (M := M) (by omega)
  have key := gap_lemma hu (a := M.factorial + 3) (B := B) (by omega) (by
    intro j hj1 hj2 hp
    obtain ⟨k, rfl⟩ : ∃ k, j = M.factorial + k := ⟨j - M.factorial, by omega⟩
    exact factorial_add_composite (M := M) (j := k) (by omega) (by omega) hp)
  have e : (M.factorial + 3 + 2 * B) / 2 = M.factorial / 2 + B + 1 := by omega
  rw [e] at key
  simpa [add_assoc] using key

/-- **The deviation from the index is unbounded.** -/
theorem deviation_unbounded (hu : ∀ n, (u n + u (n + 1)).Prime) (B N : ℕ) :
    ∃ n ≥ N, B < Int.natAbs ((u n : ℤ) - n) := by
  set M := 4 * B + 3 + 2 * N
  have hM2 : 2 ≤ M := by omega
  have hfac : M ≤ M.factorial := Nat.self_le_factorial M
  have key := factorial_witness hu (B := B) (M := M) (by omega)
  have hpair := factorial_even hM2
  by_cases h : Close u B (M.factorial / 2 + B + 1)
  · refine ⟨M.factorial / 2 + B + 2, by omega, ?_⟩
    have h2 : ¬ Close u B (M.factorial / 2 + B + 2) := fun h2 => key ⟨h, h2⟩
    rw [close_iff_natAbs] at h2; omega
  · refine ⟨M.factorial / 2 + B + 1, by omega, ?_⟩
    rw [close_iff_natAbs] at h; omega

/-! ## Counting pairs of close indices -/

/-- For `n < N`, there are at most `(2B + 1) π(2N + 2B)` pairs of consecutive
close indices. -/
theorem card_close_pairs (hu : ∀ n, (u n + u (n + 1)).Prime) (B N : ℕ) :
    #{n ∈ range N | Close u B n ∧ Close u B (n + 1)} ≤
      (2 * B + 1) * Nat.primeCounting (2 * N + 2 * B) := by
  classical
  set S := {n ∈ range N | Close u B n ∧ Close u B (n + 1)}
  let F : ℕ → ℕ × ℕ := fun n => (u n + u (n + 1), n + B - (u n + u (n + 1) - 1) / 2)
  have hmaps : ∀ n ∈ S, F n ∈ (Nat.primesLE (2 * N + 2 * B)) ×ˢ range (2 * B + 1) := by
    intro n hn
    simp only [S, mem_filter, mem_range] at hn
    obtain ⟨hnN, h0, h1⟩ := hn
    have := sum_bounds h0 h1
    simp only [F, mem_product, mem_range, Nat.primesLE, Nat.primesBelow, mem_filter]
    exact ⟨⟨by omega, hu n⟩, by omega⟩
  have hinj : Set.InjOn F S := by
    intro n hn m hm hF
    simp only [S, coe_filter, mem_range, Set.mem_ofPred_eq] at hn hm
    have a := sum_bounds hn.2.1 hn.2.2
    have b := sum_bounds hm.2.1 hm.2.2
    simp only [F, Prod.mk.injEq] at hF
    omega
  calc #S ≤ #((Nat.primesLE (2 * N + 2 * B)) ×ˢ range (2 * B + 1)) :=
        card_le_card_of_injOn F hmaps hinj
    _ = (2 * B + 1) * Nat.primeCounting (2 * N + 2 * B) := by
        rw [card_product, Nat.primesLE_card_eq_primeCounting, card_range, mul_comm]

/-- There are at least as many far indices as pairs `(2k, 2k+1)` that are not
both close. -/
theorem card_far_ge (B N : ℕ) :
    N / 2 ≤ #{n ∈ range N | ¬ Close u B n} +
      #{n ∈ range N | Close u B n ∧ Close u B (n + 1)} := by
  classical
  set T := {k ∈ range (N / 2) | ¬ (Close u B (2 * k) ∧ Close u B (2 * k + 1))}
  set T' := {k ∈ range (N / 2) | Close u B (2 * k) ∧ Close u B (2 * k + 1)}
  have hsplit : #T + #T' = N / 2 := by
    rw [show T = {k ∈ range (N / 2) | ¬ (Close u B (2 * k) ∧ Close u B (2 * k + 1))} from rfl,
      add_comm, card_filter_add_card_filter_not, card_range]
  have h1 : #T ≤ #{n ∈ range N | ¬ Close u B n} := by
    let g : ℕ → ℕ := fun k => if Close u B (2 * k) then 2 * k + 1 else 2 * k
    apply card_le_card_of_injOn g
    · intro k hk
      simp only [T, coe_filter, mem_range, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, g]
      split_ifs with h
      · exact ⟨by omega, fun h' => hk.2 ⟨h, h'⟩⟩
      · exact ⟨by omega, h⟩
    · intro k _ m _ hkm
      simp only [g] at hkm
      split_ifs at hkm <;> omega
  have h2 : #T' ≤ #{n ∈ range N | Close u B n ∧ Close u B (n + 1)} := by
    apply card_le_card_of_injOn (fun k => 2 * k)
    · intro k hk
      simp only [T', coe_filter, mem_range, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, hk.2⟩
    · intro k _ m _ h; simp only at h; omega
  omega

end PrimeSums.Deviation
