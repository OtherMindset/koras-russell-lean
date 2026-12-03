-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 2, file 2: B5, the minimal relation.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Minpoly.Field
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Ez

/-!
# The minimal relation `P(x, y)` between `f` and `g` (Makar-Limanov, Lemma 2)

For `f, g ∈ K[z]` with `deg f ≥ 1`, regard `K(z)` as a `K(x)`-algebra through `x ↦ f` (`AMS.Ez`).
The element `g(z)` is integral over `K[x]`, because `z` is a root of the monic polynomial
`(lc f)⁻¹ (f(y) − x) ∈ K[x][y]`. Hence its minimal polynomial `P` over the integrally closed ring
`K[x]` is monic in `y` and generates the ideal of all `H ∈ K[x][y]` with `H(f, g) = 0`:

* `AMS.evalFG f g H = H(f(z), g(z)) ∈ K(z)`, for `H ∈ K[x][y]` (coefficients are evaluated at `x = f`);
* `AMS.exists_minimal_relation`: there is a monic `P ∈ K[x][y]` of positive `y`-degree at most
  `deg f` with `evalFG f g P = 0` and `evalFG f g H = 0 ↔ P ∣ H` for all `H ∈ K[x][y]`.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

/-- `H ∈ K[x][y] ↦ H(f(z), g(z)) ∈ K(z)`: the coefficients (polynomials in `x`) are evaluated at `f`. -/
noncomputable def evalFG (f g : K[X]) (H : K[X][X]) : RatFunc K :=
  H.eval₂ (compRF f).toRingHom (algebraMap K[X] (RatFunc K) g)

section
variable (f : K[X]) [hf : Fact (0 < f.natDegree)]

noncomputable instance : Algebra K[X] (Ez K f) :=
  ((algebraMap (RatFunc K) (Ez K f)).comp (algebraMap K[X] (RatFunc K))).toAlgebra

instance : IsScalarTower K[X] (RatFunc K) (Ez K f) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : FaithfulSMul K[X] (Ez K f) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  have h1 : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective K[X] (RatFunc K)
  have h2 : Function.Injective (algebraMap (RatFunc K) (Ez K f)) := substF_injective f hf.out
  exact h2.comp h1

theorem algebraMap_Ez_poly (p : K[X]) :
    algebraMap K[X] (Ez K f) p = (compRF f p : Ez K f) := by
  show substF' f hf.out (algebraMap K[X] (RatFunc K) p) = _
  rw [compRF_apply, ← substF_algebraMap f hf.out p]
  rfl

/-- `z`, the variable of `K(z)`, inside `Ez K f`. -/
noncomputable def zEz : Ez K f := (RatFunc.X : RatFunc K)

/-- `(lc f)⁻¹ (f(y) − x) ∈ K[x][y]`, monic, with `z` as a root. -/
noncomputable def relZ : K[X][X] :=
  C (C f.leadingCoeff⁻¹) * (f.map (C : K →+* K[X]) - C X)

omit hf in
theorem relZ_monic (hf0 : 0 < f.natDegree) : (relZ f).Monic := by
  have hf' : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf0
    exact lt_irrefl 0 hf0
  have hmap : degree (f.map (C : K →+* K[X])) = degree f :=
    degree_map_eq_of_injective C_injective f
  have hdeg : degree (C X : K[X][X]) < degree (f.map (C : K →+* K[X])) := by
    rw [hmap]
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hf0)
  unfold relZ Monic
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt hdeg,
    leadingCoeff_map (C : K →+* K[X]), ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf'), C_1]

theorem algebraMap_comp_C_Ez :
    (algebraMap K[X] (Ez K f)).comp (C : K →+* K[X]) = algebraMap K (RatFunc K) := by
  ext c
  show algebraMap K[X] (Ez K f) (C c) = _
  rw [algebraMap_Ez_poly, compRF_apply, C_comp, RatFunc.algebraMap_C]
  rfl

theorem relZ_eval : (relZ f).eval₂ (algebraMap K[X] (Ez K f)) (zEz f) = 0 := by
  have hc := algebraMap_comp_C_Ez (K := K) f
  have h1 : (f.map (C : K →+* K[X])).eval₂ (algebraMap K[X] (Ez K f)) (zEz f) =
      (algebraMap K[X] (RatFunc K) f : Ez K f) := by
    rw [eval₂_map, hc]
    exact eval₂_algebraMap_X f (IsScalarTower.toAlgHom K K[X] (RatFunc K))
  have h2 : algebraMap K[X] (Ez K f) X = (algebraMap K[X] (RatFunc K) f : Ez K f) := by
    rw [algebraMap_Ez_poly, compRF_apply, X_comp]
  unfold relZ
  rw [eval₂_mul, eval₂_sub, h1, eval₂_C, eval₂_C, h2]
  exact mul_eq_zero_of_right _ (sub_self _)

theorem isIntegral_zEz : IsIntegral K[X] (zEz f) :=
  ⟨relZ f, relZ_monic f hf.out, relZ_eval f⟩

/-- `g(z)`, as an element of `Ez K f`. -/
noncomputable def gEz (g : K[X]) : Ez K f := (algebraMap K[X] (RatFunc K) g : RatFunc K)

theorem isIntegral_gEz (g : K[X]) : IsIntegral K[X] (gEz f g) := by
  have h : gEz f g = Polynomial.aeval (zEz f) (g.map (C : K →+* K[X])) := by
    rw [aeval_def, eval₂_map, algebraMap_comp_C_Ez]
    exact (eval₂_algebraMap_X g (IsScalarTower.toAlgHom K K[X] (RatFunc K))).symm
  rw [h]
  have hz := isIntegral_zEz f
  exact (adjoin_le_integralClosure hz) (aeval_mem_adjoin_singleton _ _)

theorem evalFG_eq_aeval (g : K[X]) (H : K[X][X]) :
    (evalFG f g H : Ez K f) = Polynomial.aeval (gEz f g) H := by
  rw [aeval_def]
  unfold evalFG
  congr 1
  refine RingHom.ext fun p => ?_
  exact (algebraMap_Ez_poly f p).symm

/-- **B5 (Makar-Limanov, Lemma 2).** If `deg f ≥ 1`, the minimal polynomial `P ∈ K[x][y]` of `g(z)`
over `K[x]` is monic in `y`, of `y`-degree between `1` and `deg f`, and its multiples are exactly the
`H ∈ K[x][y]` with `H(f, g) = 0`. -/
theorem exists_minimal_relation_of_fact (g : K[X]) :
    ∃ P : K[X][X], P.Monic ∧ 0 < P.natDegree ∧ P.natDegree ≤ f.natDegree ∧
      evalFG f g P = 0 ∧ ∀ H : K[X][X], evalFG f g H = 0 ↔ P ∣ H := by
  have hg := isIntegral_gEz f g
  refine ⟨minpoly K[X] (gEz f g), minpoly.monic hg, minpoly.natDegree_pos hg, ?_, ?_, ?_⟩
  · have hfin : FiniteDimensional (RatFunc K) (Ez K f) :=
      Module.finite_of_finrank_pos (by rw [finrank_Ez f]; exact hf.out)
    have h1 := minpoly.natDegree_le (A := RatFunc K) (gEz f g)
    rw [finrank_Ez f] at h1
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hg,
      (minpoly.monic hg).natDegree_map] at h1
    exact h1
  · have := evalFG_eq_aeval f g (minpoly K[X] (gEz f g))
    rw [minpoly.aeval] at this
    exact this
  · intro H
    rw [← minpoly.isIntegrallyClosed_dvd_iff hg]
    have := evalFG_eq_aeval f g H
    constructor
    · intro h
      rw [h] at this
      exact this.symm
    · intro h
      exact this.trans h

end

/-- **B5, without the `Fact` wrapper.** -/
theorem exists_minimal_relation (f g : K[X]) (hf : 0 < f.natDegree) :
    ∃ P : K[X][X], P.Monic ∧ 0 < P.natDegree ∧ P.natDegree ≤ f.natDegree ∧
      evalFG f g P = 0 ∧ ∀ H : K[X][X], evalFG f g H = 0 ↔ P ∣ H := by
  have : Fact (0 < f.natDegree) := ⟨hf⟩
  exact exists_minimal_relation_of_fact f g

end AMS
