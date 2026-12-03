-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 4: mixed radix (Makar-Limanov Lemma 3(b)).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Mixed radix: the `y`-degrees of standard monomials

For a sequence `a 0, a 1, …` put `D k = a 0 ⋯ a (k-1)`. In Makar-Limanov's proof `D k` is the
`y`-degree of `g_k`, and a standard monomial `g_0^{j_0} ⋯ g_{N-1}^{j_{N-1}}` (`j_l < a l`) has
`y`-degree `∑ j_l D l`. This file proves that these `y`-degrees are exactly `0, 1, …, D N - 1`,
each once (Makar-Limanov, Lemma 3(b)): `mixedRadix_lt`, `mixedRadix_inj`, `mixedRadix_surj`.
Pure arithmetic on `ℕ`; no hypothesis on the `a l` except where stated.
-/

namespace AMS.MixedRadix

/-- `D a k = a 0 * ⋯ * a (k-1)`. -/
def D (a : ℕ → ℕ) (k : ℕ) : ℕ := ∏ l ∈ Finset.range k, a l

theorem D_zero (a : ℕ → ℕ) : D a 0 = 1 := by
  simp [D]

theorem D_succ (a : ℕ → ℕ) (k : ℕ) : D a (k + 1) = D a k * a k := by
  simp [D, Finset.prod_range_succ]

theorem D_pos {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (k : ℕ) : 0 < D a k := by
  induction k with
  | zero => rw [D_zero]; exact Nat.one_pos
  | succ k ih => rw [D_succ]; exact Nat.mul_pos ih (ha k)

/-- The value `∑_{l<N} j_l D l` of a digit sequence `j`. -/
def val (a : ℕ → ℕ) (N : ℕ) (j : ℕ → ℕ) : ℕ := ∑ l ∈ Finset.range N, j l * D a l

theorem val_succ (a : ℕ → ℕ) (N : ℕ) (j : ℕ → ℕ) :
    val a (N + 1) j = val a N j + j N * D a N := by
  simp [val, Finset.sum_range_succ]

/-- Standard digits give values below `D N`. -/
theorem mixedRadix_lt (a : ℕ → ℕ) (N : ℕ) (j : ℕ → ℕ) (hj : ∀ l < N, j l < a l) :
    val a N j < D a N := by
  induction N with
  | zero => simp [val, D]
  | succ N ih =>
    rw [val_succ, D_succ]
    have h1 := ih (fun l hl => hj l (Nat.lt_succ_of_lt hl))
    have h2 : j N + 1 ≤ a N := hj N (Nat.lt_add_one N)
    calc val a N j + j N * D a N < D a N + j N * D a N := Nat.add_lt_add_right h1 _
      _ = (j N + 1) * D a N := by ring
      _ ≤ a N * D a N := Nat.mul_le_mul_right _ h2
      _ = D a N * a N := Nat.mul_comm _ _

/-- Standard digits are determined by their value. -/
theorem mixedRadix_inj (a : ℕ → ℕ) (N : ℕ) (j j' : ℕ → ℕ) (hj : ∀ l < N, j l < a l)
    (hj' : ∀ l < N, j' l < a l) (h : val a N j = val a N j') : ∀ l < N, j l = j' l := by
  induction N with
  | zero => intro l hl; exact absurd hl (Nat.not_lt_zero l)
  | succ N ih =>
    have hjN : ∀ l < N, j l < a l := fun l hl => hj l (Nat.lt_succ_of_lt hl)
    have hj'N : ∀ l < N, j' l < a l := fun l hl => hj' l (Nat.lt_succ_of_lt hl)
    have h1 := mixedRadix_lt a N j hjN
    have h1' := mixedRadix_lt a N j' hj'N
    rw [val_succ, val_succ] at h
    have hD : 0 < D a N := by
      have := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
      exact this
    have htop : j N = j' N := by
      have e1 : (val a N j + j N * D a N) / D a N = j N := by
        rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h1, Nat.zero_add]
      have e2 : (val a N j' + j' N * D a N) / D a N = j' N := by
        rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h1', Nat.zero_add]
      rw [← e1, ← e2, h]
    have hlow : val a N j = val a N j' := by
      rw [htop] at h
      omega
    intro l hl
    rcases Nat.lt_or_ge l N with hlt | hge
    · exact ih hjN hj'N hlow l hlt
    · have hlN : l = N := by omega
      rw [hlN]
      exact htop

/-- Every number below `D N` is the value of standard digits. -/
theorem mixedRadix_surj {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (N : ℕ) (t : ℕ) (ht : t < D a N) :
    ∃ j : ℕ → ℕ, (∀ l < N, j l < a l) ∧ val a N j = t := by
  induction N generalizing t with
  | zero =>
    refine ⟨fun _ => 0, fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    rw [D_zero] at ht
    have : t = 0 := by omega
    simp [val, this]
  | succ N ih =>
    have hD : 0 < D a N := D_pos ha N
    rw [D_succ] at ht
    obtain ⟨j, hj, hval⟩ := ih (t % D a N) (Nat.mod_lt _ hD)
    refine ⟨fun l => if l = N then t / D a N else j l, ?_, ?_⟩
    · intro l hl
      by_cases hlN : l = N
      · dsimp only
        rw [ite_eq_left hlN, hlN]
        exact (Nat.div_lt_iff_lt_mul hD).mpr (by rw [Nat.mul_comm]; exact ht)
      · dsimp only
        rw [ite_eq_right hlN]
        exact hj l (by omega)
    · rw [val_succ, ite_eq_left rfl]
      have hsame : val a N (fun l => if l = N then t / D a N else j l) = val a N j := by
        apply Finset.sum_congr rfl
        intro l hl
        dsimp only
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hl))]
      rw [hsame, hval, Nat.mod_add_div' t (D a N)]

end AMS.MixedRadix
