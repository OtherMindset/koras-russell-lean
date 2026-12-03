-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 7: the substitution x ↦ f on K(x).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Ring

/-!
# The substitution `x ↦ f` from `K(x)` to `K(z)`

For `f ∈ K[z]` of degree `n ≥ 1`, `AMS.substF f hf : K(x) →ₐ[K] K(z)` sends `p/q` to `p(f)/q(f)`.
It multiplies degrees by `n` (`AMS.intDegree_substF`), which is what makes the `K(f)`-coefficients in
Makar-Limanov's proof shift degrees by multiples of `n`.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem comp_ne_zero_of_natDegree_pos {f p : K[X]} (hf : 0 < f.natDegree) (hp : p ≠ 0) :
    p.comp f ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.mp h with h1 | ⟨_, h2⟩
  · exact hp h1
  · rw [h2, natDegree_C] at hf
    exact lt_irrefl 0 hf

/-- `p ↦ p(f)`, into `K(z)`. -/
noncomputable def compRF (f : K[X]) : K[X] →ₐ[K] RatFunc K :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (aeval f)

theorem compRF_apply (f p : K[X]) : compRF f p = algebraMap K[X] (RatFunc K) (p.comp f) := by
  rw [compRF, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, comp_eq_aeval]

theorem compRF_le (f : K[X]) (hf : 0 < f.natDegree) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors (RatFunc K)).comap (compRF f) := by
  intro p hp
  rw [Submonoid.mem_comap]
  apply mem_nonZeroDivisors_of_ne_zero
  rw [compRF_apply]
  exact RatFunc.algebraMap_ne_zero
    (comp_ne_zero_of_natDegree_pos hf (nonZeroDivisors.ne_zero hp))

/-- The substitution `x ↦ f`, `K(x) → K(z)`. -/
noncomputable def substF (f : K[X]) (hf : 0 < f.natDegree) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (compRF f) (compRF_le f hf)

theorem substF_apply (f : K[X]) (hf : 0 < f.natDegree) (φ : RatFunc K) :
    substF f hf φ = algebraMap K[X] (RatFunc K) (φ.num.comp f) /
      algebraMap K[X] (RatFunc K) (φ.denom.comp f) := by
  rw [substF, RatFunc.liftAlgHom_apply, compRF_apply, compRF_apply]

theorem substF_algebraMap (f : K[X]) (hf : 0 < f.natDegree) (p : K[X]) :
    substF f hf (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (p.comp f) := by
  have h := RatFunc.liftAlgHom_apply_div (compRF f) (compRF_le f hf) p 1
  rw [map_one, div_one, map_one, div_one] at h
  rw [substF, h, compRF_apply]

theorem substF_X (f : K[X]) (hf : 0 < f.natDegree) :
    substF f hf RatFunc.X = algebraMap K[X] (RatFunc K) f := by
  rw [← RatFunc.algebraMap_X, substF_algebraMap, X_comp]

theorem substF_injective (f : K[X]) (hf : 0 < f.natDegree) : Function.Injective (substF f hf) :=
  (substF f hf).toRingHom.injective

/-- **Degrees multiply by `n`:** `deg φ(f) = deg f · deg φ`. -/
theorem intDegree_substF (f : K[X]) (hf : 0 < f.natDegree) (φ : RatFunc K) (hφ : φ ≠ 0) :
    RatFunc.intDegree (substF f hf φ) = (f.natDegree : ℤ) * RatFunc.intDegree φ := by
  have hn : φ.num.comp f ≠ 0 := comp_ne_zero_of_natDegree_pos hf (RatFunc.num_ne_zero hφ)
  have hd : φ.denom.comp f ≠ 0 := comp_ne_zero_of_natDegree_pos hf (RatFunc.denom_ne_zero φ)
  rw [substF_apply, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hn)
    (RatFunc.algebraMap_ne_zero hd), RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
    natDegree_comp, natDegree_comp]
  show _ = (f.natDegree : ℤ) * ((φ.num.natDegree : ℤ) - φ.denom.natDegree)
  push_cast
  ring

end AMS
