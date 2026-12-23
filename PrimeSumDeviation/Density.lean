/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PrimeSumDeviation.Basic

/-!
# Density of close pairs and of far indices, from Chebyshev's bound
-/

@[expose] public section

open Finset Filter Topology Real

namespace PrimeSumDeviation

/-- Chebyshev for an integer: `π(x) ≤ 2 log 4 · x / log x + √x`. -/
lemma pi_nat_le {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) ≤ 2 * log 4 * x / log x + √x := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have h := Chebyshev.pi_le_log4_mul_div hx'
  rw [Nat.floor_natCast, Real.log_sqrt (by positivity)] at h
  have hl : 0 < log (x : ℝ) := Real.log_pos hx'
  calc (Nat.primeCounting x : ℝ) ≤ log 4 * x / (log x / 2) + √x := h
    _ = 2 * log 4 * x / log x + √x := by field_simp

variable {u : ℕ → ℕ}

/-- Explicit bound: for `2 ≤ N` and `B ≤ N`,
`#{n < N : indices n and n+1 close} ≤ (2B+1)(8 log 4 · N / log N + 2√N)`. -/
theorem card_close_pairs_le (hu : ∀ n, (u n + u (n + 1)).Prime) {B N : ℕ}
    (hN : 2 ≤ N) (hB : B ≤ N) :
    (#{n ∈ range N | Close u B n ∧ Close u B (n + 1)} : ℝ) ≤
      (2 * B + 1) * (8 * log 4 * N / log N + 2 * √N) := by
  have h1 := card_close_pairs hu B N
  have h1' : (#{n ∈ range N | Close u B n ∧ Close u B (n + 1)} : ℝ) ≤
      (2 * B + 1) * (Nat.primeCounting (2 * N + 2 * B) : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ?_
  gcongr
  set x := 2 * N + 2 * B with hxdef
  have hx2 : 2 ≤ x := by omega
  refine (pi_nat_le hx2).trans ?_
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hxle : (x : ℝ) ≤ 4 * N := by
    have : x ≤ 4 * N := by omega
    exact_mod_cast this
  have hxge : (N : ℝ) ≤ x := by
    have : N ≤ x := by omega
    exact_mod_cast this
  have hlN : 0 < log (N : ℝ) := Real.log_pos (by linarith)
  have hlx : log (N : ℝ) ≤ log x := Real.log_le_log (by linarith) hxge
  have hl4 : 0 < log (4 : ℝ) := Real.log_pos (by norm_num)
  have ha : 2 * log 4 * (x : ℝ) / log x ≤ 8 * log 4 * N / log N := by
    rw [div_le_div_iff₀ (by linarith) hlN]
    have : 0 ≤ (x : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlx (by positivity : (0:ℝ) ≤ 2 * log 4 * x),
      mul_le_mul_of_nonneg_left hxle (by positivity : (0:ℝ) ≤ 2 * log 4 * log x)]
  have hb : √(x : ℝ) ≤ 2 * √N := by
    calc √(x : ℝ) ≤ √(4 * N) := Real.sqrt_le_sqrt hxle
      _ = 2 * √N := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  linarith

lemma tendsto_inv_log :
    Tendsto (fun N : ℕ => (log N)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Close pairs have density zero** when `B = B(N)` satisfies `B(N) / log N → 0`
(in particular for constant `B`). -/
theorem close_pairs_density_zero (hu : ∀ n, (u n + u (n + 1)).Prime) (B : ℕ → ℕ)
    (hB : Tendsto (fun N : ℕ => (B N : ℝ) / log N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (#{n ∈ range N | Close u (B N) n ∧ Close u (B N) (n + 1)} : ℝ) / N)
      atTop (𝓝 0) := by
  have hlog := tendsto_inv_log
  -- c N = (2B+1)/log N → 0
  have hc : Tendsto (fun N : ℕ => (2 * (B N : ℝ) + 1) / log N) atTop (𝓝 0) := by
    have := (hB.const_mul 2).add hlog
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun N => by ring)
  -- log N · √N / N → 0
  have hlsq : Tendsto (fun N : ℕ => log (N : ℝ) * √(N : ℝ) / N) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
    have h' := h.comp tendsto_natCast_atTop_atTop
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    rw [← Real.sqrt_eq_rpow]
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
    rw [eq_div_iff hN'.ne', div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc,
      Real.mul_self_sqrt hN'.le]
  have hmajor : Tendsto (fun N : ℕ =>
      (2 * (B N : ℝ) + 1) / log N * (8 * log 4) +
      (2 * (B N : ℝ) + 1) / log N * (2 * (log N * √(N : ℝ) / N))) atTop (𝓝 0) := by
    have := (hc.mul_const (8 * log 4)).add (hc.mul (hlsq.const_mul 2))
    simpa using this
  have hBle : ∀ᶠ N : ℕ in atTop, B N ≤ N := by
    -- B N ≤ log N eventually, and log N ≤ N
    have h1 : ∀ᶠ N : ℕ in atTop, (B N : ℝ) / log N < 1 :=
      hB.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, eventually_ge_atTop 2] with N h hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hl : 0 < log (N : ℝ) := Real.log_pos hN'
    have : (B N : ℝ) < log N := by rwa [div_lt_one hl] at h
    have : (B N : ℝ) < N := this.trans_le ((Real.log_le_sub_one_of_pos (by linarith)).trans
      (by linarith))
    exact_mod_cast this.le
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hmajor
  filter_upwards [hBle, eventually_ge_atTop 2] with N hBN hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hl : 0 < log (N : ℝ) := Real.log_pos (by linarith)
  have key := card_close_pairs_le (u := u) hu hN hBN
  rw [div_le_iff₀ hNp]
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **Far indices have lower density at least `1/2`**, for every fixed `B`. -/
theorem far_lower_density_close (hu : ∀ n, (u n + u (n + 1)).Prime) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 / 2 - ε) * N ≤ (#{n ∈ range N | ¬ Close u B n} : ℝ) := by
  have hd := close_pairs_density_zero hu (fun _ => B) (by
    have := (tendsto_const_nhds (x := (B : ℝ))).mul tendsto_inv_log
    simp only [mul_zero] at this
    exact this.congr (fun N => by simp [div_eq_mul_inv]))
  have h1 : ∀ᶠ N : ℕ in atTop,
      (#{n ∈ range N | Close u B n ∧ Close u B (n + 1)} : ℝ) / N < ε / 2 :=
    hd.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, eventually_ge_atTop (⌈2 / ε⌉₊ + 1)] with N h hN
  have hNp : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNe : 2 / ε ≤ N := by
    have := Nat.le_ceil (2 / ε)
    have h' : (⌈2 / ε⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈2 / ε⌉₊ ≤ N)
    linarith
  have hc := card_far_ge (u := u) B N
  have hc' : ((N / 2 : ℕ) : ℝ) ≤ (#{n ∈ range N | ¬ Close u B n} : ℝ) +
      (#{n ∈ range N | Close u B n ∧ Close u B (n + 1)} : ℝ) := by exact_mod_cast hc
  have hhalf : (N : ℝ) / 2 - 1 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N / 2) + 1 := by omega
    have h' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  rw [div_lt_iff₀ hNp] at h
  have h1N : 1 ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hNe; linarith
  nlinarith

/-- **Far indices have lower density at least `1/2`**, for every fixed `B`. -/
theorem far_lower_density (hu : ∀ n, (u n + u (n + 1)).Prime) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 - ε) * N ≤ (#{n ∈ range N | B < Int.natAbs ((u n : ℤ) - n)} : ℝ) := by
  filter_upwards [far_lower_density_close hu B hε] with N h
  refine h.trans (le_of_eq ?_)
  congr 2
  ext n
  simp only [mem_filter, close_iff_natAbs, not_le]

end PrimeSumDeviation
