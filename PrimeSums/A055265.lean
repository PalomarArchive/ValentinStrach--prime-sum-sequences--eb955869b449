import Proof

/-!
# OEIS A055265 is a permutation of the positive integers (corollary of A128280)

A055265: b(1) = 1, and b(n) is the least positive integer not used so far such that
b(n-1) + b(n) is prime. Question of Dmitry Kamenetsky (OEIS, 2009): does every positive
integer appear?

Here `b n` stands for A055265(n + 1). We prove A128280(n + 1) = f(A055265(n + 1)), where `f`
swaps 1 and 2, 3 and 4, 5 and 6, etc. (formula stated by M. F. Hasler, OEIS A128280, 2020).
Bijectivity of A128280, proved in Lean in lefttosolve2/open-math-agents
(`OMA.solution`, proofs/oeis-a128280.lean, see `upstream/`), then gives that of A055265.
-/

namespace PrimeSums.A055265

open OMA.S_oeis_a128280

/-- The terms A055265(1), ..., A055265(n + 1). -/
noncomputable def pre' : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let p := pre' n
    p ++ [sInf {m : ℕ | 0 < m ∧ m ∉ p ∧ (p.getLastD 0 + m).Prime}]

/-- `b n` = A055265(n + 1). -/
noncomputable def b (n : ℕ) : ℕ := (pre' n).getLastD 0

/-- The swap 1 ↔ 2, 3 ↔ 4, 5 ↔ 6, ... -/
def f (k : ℕ) : ℕ := if k % 2 = 1 then k + 1 else k - 1

lemma f_f {k : ℕ} (hk : 0 < k) : f (f k) = k := by
  unfold f; split_ifs <;> omega

lemma f_pos {k : ℕ} (hk : 0 < k) : 0 < f k := by
  unfold f; split_ifs <;> omega

lemma f_inj {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : f x = f y) : x = y := by
  rw [← f_f hx, ← f_f hy, h]

/-- On two integers of opposite parities, f preserves the sum. -/
lemma f_add {x m : ℕ} (hx : 0 < x) (hm : 0 < m) (h : (x + m) % 2 = 1) : f x + f m = x + m := by
  unfold f; split_ifs <;> omega

/-- On integers of the same parity, f is strictly increasing. -/
lemma f_le {x m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (h1 : (x + m) % 2 = 1) (h2 : (x + m') % 2 = 1) (h : m ≤ m') :
    f m ≤ f m' := by
  unfold f; split_ifs <;> omega

lemma cand_nonempty (p : List ℕ) :
    ({m : ℕ | 0 < m ∧ m ∉ p ∧ (p.getLastD 0 + m).Prime}).Nonempty := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p.sum + p.getLastD 0 + 2)
  refine ⟨q - p.getLastD 0, by omega, fun hm => ?_, ?_⟩
  · have := List.le_sum_of_mem hm
    omega
  · rwa [show p.getLastD 0 + (q - p.getLastD 0) = q by omega]

lemma b_succ (n : ℕ) : b (n + 1) = sInf {m : ℕ | 0 < m ∧ m ∉ pre' n ∧ (b n + m).Prime} := by
  unfold b; rw [pre', List.getLastD_concat]

lemma b_succ_spec (n : ℕ) : 0 < b (n + 1) ∧ b (n + 1) ∉ pre' n ∧ (b n + b (n + 1)).Prime := by
  rw [b_succ]; exact Nat.sInf_mem (cand_nonempty (pre' n))

lemma pre'_succ (n : ℕ) : pre' (n + 1) = pre' n ++ [b (n + 1)] := by
  rw [b_succ]; rfl

lemma a_succ' (n : ℕ) : a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ (a n + m).Prime} := by
  unfold a; rw [pre, List.getLastD_concat]

lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 1)] := by
  rw [a_succ']; rfl

lemma b_mem (n : ℕ) : b n ∈ pre' n := by
  cases n with
  | zero => simp [b, pre']
  | succ n => rw [pre'_succ]; simp

lemma pos_of_mem : ∀ n, ∀ y ∈ pre' n, 0 < y := by
  intro n
  induction n with
  | zero => simp [pre']
  | succ n ih =>
    intro y hy
    rw [pre'_succ, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ih y hy
    · exact (b_succ_spec n).1

lemma b_pos (n : ℕ) : 0 < b n := pos_of_mem n _ (b_mem n)

lemma pre'_last (n : ℕ) : ∃ l, pre' n = l ++ [b n] := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n => exact ⟨pre' n, pre'_succ n⟩

/-- Core of the proof: the two greedy constructions correspond under f. -/
theorem pre_eq : ∀ n, pre (n + 1) = 0 :: (pre' n).map f := by
  intro n
  induction n with
  | zero =>
    rw [pre_succ, PrimeWalk.a_one]; simp [pre, pre', f]
  | succ n ih =>
    have hx : a (n + 1) = f (b n) := by
      obtain ⟨l, hl⟩ := pre'_last n
      have : a (n + 1) = (pre (n + 1)).getLastD 0 := rfl
      rw [this, ih, hl, List.map_append, List.map_singleton, ← List.cons_append,
        List.getLastD_concat]
    obtain ⟨hy0, hyn, hyp⟩ := b_succ_spec n
    have hx0 := b_pos n
    have hxy : b n ≠ b (n + 1) := fun h => hyn (h ▸ b_mem n)
    have hodd : (b n + b (n + 1)) % 2 = 1 := by
      rcases hyp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hmem0 : (0 : ℕ) ∈ pre (n + 1) := by rw [ih]; simp
    have hin : f (b (n + 1)) ∈ {m : ℕ | m ∉ pre (n + 1) ∧ (a (n + 1) + m).Prime} := by
      refine ⟨fun h => ?_, ?_⟩
      · rw [ih, List.mem_cons, List.mem_map] at h
        rcases h with h | ⟨z, hz, hfz⟩
        · exact absurd h (f_pos hy0).ne'
        · exact hyn (f_inj (pos_of_mem n z hz) hy0 hfz ▸ hz)
      · rw [hx, f_add hx0 hy0 hodd]; exact hyp
    have hlow : ∀ m' ∈ {m : ℕ | m ∉ pre (n + 1) ∧ (a (n + 1) + m).Prime},
        f (b (n + 1)) ≤ m' := by
      rintro m' ⟨hm'n, hm'p⟩
      have hm'0 : 0 < m' := Nat.pos_of_ne_zero (fun h => hm'n (h ▸ hmem0))
      have hax : a (n + 1) ∈ pre (n + 1) := PrimeWalk.a_mem_pre le_rfl
      have hne : a (n + 1) ≠ m' := fun h => hm'n (h ▸ hax)
      have hfx0 : 0 < f (b n) := f_pos hx0
      rw [hx] at hm'p hne
      have hodd' : (f (b n) + m') % 2 = 1 := by
        rcases hm'p.eq_two_or_odd with h | h
        · omega
        · exact h
      have hsum : f (f (b n)) + f m' = f (b n) + m' := f_add hfx0 hm'0 hodd'
      rw [f_f hx0] at hsum
      have hm0 : 0 < f m' := f_pos hm'0
      have hmB : f m' ∈ {m : ℕ | 0 < m ∧ m ∉ pre' n ∧ (b n + m).Prime} := by
        refine ⟨hm0, fun h => hm'n ?_, by rw [hsum]; exact hm'p⟩
        rw [ih, List.mem_cons, List.mem_map]
        exact Or.inr ⟨f m', h, f_f hm'0⟩
      have hle : b (n + 1) ≤ f m' := by rw [b_succ]; exact Nat.sInf_le hmB
      have hodd2 : (b n + f m') % 2 = 1 := by omega
      have := f_le hy0 hm0 hodd hodd2 hle
      rwa [f_f hm'0] at this
    have hA : a (n + 2) = f (b (n + 1)) := by
      rw [a_succ']
      exact le_antisymm (Nat.sInf_le hin) (le_csInf ⟨_, hin⟩ hlow)
    rw [pre_succ, ih, hA, pre'_succ, List.map_append, List.map_singleton, List.cons_append]

theorem a_eq (n : ℕ) : a (n + 1) = f (b n) := by
  obtain ⟨l, hl⟩ := pre'_last n
  have : a (n + 1) = (pre (n + 1)).getLastD 0 := rfl
  rw [this, pre_eq, hl, List.map_append, List.map_singleton, ← List.cons_append,
    List.getLastD_concat]

/-- A055265 is injective. -/
theorem b_injective : Function.Injective b := by
  intro i j h
  have := congrArg f h
  rw [← a_eq, ← a_eq] at this
  exact Nat.succ.inj (PrimeWalk.a_injective this)

/-- Every positive integer appears in A055265 (Kamenetsky's question, 2009). -/
theorem b_surjective (m : ℕ) (hm : 0 < m) : ∃ n, b n = m := by
  obtain ⟨j, hj⟩ := OMA.solution.2 (f m)
  cases j with
  | zero => exact absurd (hj.symm.trans PrimeWalk.a_zero) (f_pos hm).ne'
  | succ n => exact ⟨n, f_inj (b_pos n) hm (by rw [← a_eq, hj])⟩

/-- Main statement: n ↦ A055265(n + 1) is a bijection from ℕ onto the positive integers. -/
theorem main : Function.Injective b ∧ (∀ n, 0 < b n) ∧ ∀ m, 0 < m → ∃ n, b n = m :=
  ⟨b_injective, b_pos, b_surjective⟩

end PrimeSums.A055265

#print axioms PrimeSums.A055265.main
