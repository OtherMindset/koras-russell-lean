-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 8: injectivity of embL, nonnegativity bridge.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps

/-!
# Two bridging facts (from the second pass, G2 and G3)

* `embX_injective`, `embL_injective`: `K[x] ⊆ L` and `K[x][y] ⊆ L` are embeddings.
* `intDegree_eps_nonneg_of_isPoly`: if `h ∈ K[x][y]` (`IsPoly h`) then `deg ε(h) ≥ 0` (when `ε(h) ≠ 0` is not
  needed: `intDegree 0 = 0`). With Lemma 6 this gives `m_k ≥ 0`.
-/

open Polynomial AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

theorem embL_C (p : K[X]) : (embL (C p) : LR K) = embX p := by
  show eval₂ embX (single (mon 1 0) (1 : K)) (C p) = _
  rw [eval₂_C]

theorem embX_injective : Function.Injective (embX : K[X] →+* LR K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext i
  have h := coeff_embL (C p) 0 (i : ℤ)
  rw [embL_C, hp] at h
  simp at h
  simpa using h.symm

theorem embL_injective : Function.Injective (embL : K[X][X] →+* LR K) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  ext j i
  have h := coeff_embL H j (i : ℤ)
  rw [hH] at h
  simp at h
  simpa using h.symm

/-- `ε` of an element of `K[x][y]` is a polynomial in `z`. -/
theorem eps_embL_eq (f g : K[X]) (hf : f ≠ 0) (H : K[X][X]) :
    ∃ q : K[X], eps f g hf (embL H) = algebraMap K[X] (RatFunc K) q := by
  refine ⟨H.eval₂ (Polynomial.aeval f).toRingHom g, ?_⟩
  unfold eps
  rw [evalL_embL]
  rw [Polynomial.hom_eval₂ H (Polynomial.aeval f).toRingHom (algebraMap K[X] (RatFunc K))]
  congr 1
  refine RingHom.ext fun p => ?_
  simp [Polynomial.aeval_algebraMap_apply]

/-- The bridge for `m_k ≥ 0`: `deg ε(h) ≥ 0` for `h ∈ K[x][y]`. -/
theorem intDegree_eps_nonneg_of_isPoly (f g : K[X]) (hf : f ≠ 0) {h : LR K} (hh : IsPoly h) :
    0 ≤ RatFunc.intDegree (eps f g hf h) := by
  obtain ⟨H, rfl⟩ := exists_embL_of_isPoly hh
  obtain ⟨q, hq⟩ := eps_embL_eq f g hf H
  rw [hq, RatFunc.intDegree_polynomial]
  exact Int.natCast_nonneg _

end AMS
