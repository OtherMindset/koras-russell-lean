-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tools for the Koras–Russell LINW certificates: a root of a complex polynomial in Horner form

`exists_root_horner` turns the fundamental theorem of algebra (`Complex.exists_root`) into the
form used by the class certificates: a polynomial `b + s * (… + s * a)` with `a ≠ 0` and at least
one `s` has a complex root `s`.
-/

noncomputable section

namespace KRTools

/-- Horner form with the constant term first and the leading coefficient `a` last:
`hornerC a [b₀, b₁, …, b_{n-1}] s = b₀ + s * (b₁ + s * (… + s * (b_{n-1} + s * a)))`. -/
def hornerC (a : ℂ) : List ℂ → ℂ → ℂ
  | [], _ => a
  | b :: l, s => b + s * hornerC a l s

/-- The polynomial whose value is `hornerC a l`. -/
def hornerPoly (a : ℂ) : List ℂ → Polynomial ℂ
  | [] => Polynomial.C a
  | b :: l => Polynomial.C b + Polynomial.X * hornerPoly a l

theorem hornerPoly_eval (a : ℂ) (l : List ℂ) (s : ℂ) :
    (hornerPoly a l).eval s = hornerC a l s := by
  induction l with
  | nil => simp only [hornerPoly, hornerC, Polynomial.eval_C]
  | cons b l ih =>
    simp only [hornerPoly, hornerC, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]

theorem hornerPoly_degree (a : ℂ) (ha : a ≠ 0) (l : List ℂ) :
    (hornerPoly a l).degree = (l.length : WithBot ℕ) := by
  induction l with
  | nil =>
    rw [List.length_nil, Nat.cast_zero]
    exact Polynomial.degree_C ha
  | cons b l ih =>
    have hX : (Polynomial.X * hornerPoly a l).degree = ((l.length + 1 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, Polynomial.degree_mul_X, ih, Nat.cast_add_one]
    have hlt : (Polynomial.C b).degree < (Polynomial.X * hornerPoly a l).degree :=
      Polynomial.degree_lt_degree (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_eq_of_degree_eq_some hX]
        exact Nat.succ_pos _)
    show (Polynomial.C b + Polynomial.X * hornerPoly a l).degree =
      (((b :: l).length : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hX, List.length_cons]

/-- Fundamental theorem of algebra in Horner form: `b + s * (… + s * a)` with `a ≠ 0` and at
least one `s` has a complex root. -/
theorem exists_root_horner (l : List ℂ) (a : ℂ) (ha : a ≠ 0) (b : ℂ) :
    ∃ s : ℂ, hornerC a (b :: l) s = 0 := by
  have hdeg : 0 < (hornerPoly a (b :: l)).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_eq_of_degree_eq_some (hornerPoly_degree a ha (b :: l))]
      exact Nat.succ_pos _)
  obtain ⟨s, hs⟩ := Complex.exists_root hdeg
  exact ⟨s, (hornerPoly_eval a (b :: l) s).symm.trans hs.eq_zero⟩

end KRTools
