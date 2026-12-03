-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 8: K(z) as a K(x)-algebra via x ↦ f (B4).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.Ring

/-!
# `K(z)` as an algebra over `K(x)` through `x ↦ f`, and `[K(z) : K(x)] = deg f`

`AMS.Ez K f` is a copy of `K(z) = RatFunc K` (a type synonym, to avoid a second `RatFunc K`-algebra
structure on `RatFunc K` itself), made a `K(x)`-algebra by the substitution `x ↦ f`
(`AMS.substF`, repeated here so the file stands alone). Main result (blueprint B4, Makar-Limanov
Lemma 1): `AMS.finrank_Ez : Module.finrank (RatFunc K) (Ez K f) = natDegree f`, transferred from
Mathlib's `RatFunc.finrank_eq_max_natDegree`.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem comp_ne_zero_of_natDegree_pos' {f p : K[X]} (hf : 0 < f.natDegree) (hp : p ≠ 0) :
    p.comp f ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.mp h with h1 | ⟨_, h2⟩
  · exact hp h1
  · rw [h2, natDegree_C] at hf
    exact lt_irrefl 0 hf

/-- `p ↦ p(f)`, into `K(z)`. -/
noncomputable def compRF' (f : K[X]) : K[X] →ₐ[K] RatFunc K :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (aeval f)

theorem compRF'_le (f : K[X]) (hf : 0 < f.natDegree) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors (RatFunc K)).comap (compRF' f) := by
  intro p hp
  rw [Submonoid.mem_comap]
  apply mem_nonZeroDivisors_of_ne_zero
  rw [compRF', AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← comp_eq_aeval]
  exact RatFunc.algebraMap_ne_zero
    (comp_ne_zero_of_natDegree_pos' hf (nonZeroDivisors.ne_zero hp))

/-- The substitution `x ↦ f`, `K(x) → K(z)` (same as `AMS.substF` in AMS_Subst.lean). -/
noncomputable def substF' (f : K[X]) (hf : 0 < f.natDegree) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (compRF' f) (compRF'_le f hf)

theorem substF'_X (f : K[X]) (hf : 0 < f.natDegree) :
    substF' f hf RatFunc.X = algebraMap K[X] (RatFunc K) f := by
  have h := RatFunc.liftAlgHom_apply_div (compRF' f) (compRF'_le f hf) Polynomial.X 1
  rw [map_one, div_one, map_one, div_one, RatFunc.algebraMap_X] at h
  rw [substF', h, compRF', AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, aeval_X]

/-- `K(z)`, to be viewed as a `K(x)`-algebra through `x ↦ f`. -/
def Ez (K : Type*) [Field K] (_f : K[X]) : Type _ := RatFunc K

noncomputable instance (f : K[X]) : Field (Ez K f) := inferInstanceAs (Field (RatFunc K))

noncomputable instance (f : K[X]) [hf : Fact (0 < f.natDegree)] : Algebra (RatFunc K) (Ez K f) :=
  (substF' f hf.out).toRingHom.toAlgebra

theorem algebraMap_Ez (f : K[X]) [hf : Fact (0 < f.natDegree)] (φ : RatFunc K) :
    (algebraMap (RatFunc K) (Ez K f) φ : RatFunc K) = substF' f hf.out φ := rfl

/-- The image of the substitution is `K(f)`. -/
theorem map_top_substF' (f : K[X]) (hf : 0 < f.natDegree) :
    (⊤ : IntermediateField K (RatFunc K)).map (substF' f hf) =
      IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) f} := by
  rw [← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton, substF'_X]

/-- **`[K(z) : K(x)] = deg f`** for the substitution `x ↦ f` (Makar-Limanov, Lemma 1). -/
theorem finrank_Ez (f : K[X]) [hf : Fact (0 < f.natDegree)] :
    Module.finrank (RatFunc K) (Ez K f) = f.natDegree := by
  let i : RatFunc K ≃+* IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) f} :=
    ((IntermediateField.topEquiv.symm.trans
      (IntermediateField.equivMap ⊤ (substF' f hf.out))).trans
        (IntermediateField.equivOfEq (map_top_substF' f hf.out))).toRingEquiv
  let j : Ez K f ≃+* RatFunc K := RingEquiv.refl (RatFunc K)
  have hc : (algebraMap (IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) f}) (RatFunc K)).comp
      i.toRingHom = j.toRingHom.comp (algebraMap (RatFunc K) (Ez K f)) := by
    ext φ
    rfl
  rw [Algebra.finrank_eq_of_equiv_equiv i j hc, RatFunc.finrank_eq_max_natDegree,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one, max_eq_left (Nat.zero_le _)]

end AMS
