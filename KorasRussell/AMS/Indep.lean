-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 2, file 1: B3, independence by degree mod n.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Ez

/-!
# Elements of `K(z)` with degrees distinct modulo `n = deg f` are `K(f)`-linearly independent

Blueprint item B3 (Makar-Limanov, proof of Lemma 4 in the form needed for the basis of
`K(z)` over `K(x)`). In `AMS.Ez K f` (a copy of `K(z)` that is a `K(x)`-algebra through `x ↦ f`)
a family of nonzero elements whose `RatFunc.intDegree`s are pairwise incongruent modulo
`natDegree f` is linearly independent over `K(x)`. The scalar action of `φ ∈ K(x)` shifts the
degree by `n · deg φ` (`AMS.intDegree_substF`), so a nonzero combination has pairwise distinct
degrees, and `AMS.exists_intDegree_sum` rules out cancellation.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

/-- Forget the type synonym: an element of `Ez K f` as an element of `K(z) = RatFunc K`. -/
def toRF {f : K[X]} (b : Ez K f) : RatFunc K := b

/-- The scalar action of `K(x)` on `Ez K f` is multiplication by the substituted element. -/
theorem smul_Ez_eq (f : K[X]) [hf : Fact (0 < f.natDegree)] (φ : RatFunc K) (b : Ez K f) :
    toRF (φ • b : Ez K f) = substF f hf.out φ * toRF b := by
  rw [Algebra.smul_def]
  rfl

/-- The degree of `φ • b` is `n · deg φ + deg b`. -/
theorem intDegree_smul_Ez (f : K[X]) [hf : Fact (0 < f.natDegree)] {φ : RatFunc K} {b : Ez K f}
    (hφ : φ ≠ 0) (hb : b ≠ 0) :
    RatFunc.intDegree (toRF (φ • b : Ez K f)) =
      RatFunc.intDegree (toRF b) + (f.natDegree : ℤ) * RatFunc.intDegree φ := by
  rw [smul_Ez_eq]
  have h1 : substF f hf.out φ ≠ 0 := by
    intro h
    exact hφ ((substF_injective f hf.out) (by rw [h, map_zero]))
  rw [RatFunc.intDegree_mul h1 (show toRF b ≠ 0 from hb), intDegree_substF f hf.out φ hφ]
  ring

/-- **B3.** Nonzero elements of `K(z)` whose degrees are pairwise incongruent modulo
`n = deg f` are linearly independent over `K(x)` (acting through `x ↦ f`). -/
theorem linearIndependent_of_intDegree_emod {ι : Type*} (f : K[X]) [hf : Fact (0 < f.natDegree)]
    (b : ι → Ez K f) (hb0 : ∀ i, b i ≠ 0)
    (hmod : ∀ i j, i ≠ j →
      RatFunc.intDegree (toRF (b i)) % (f.natDegree : ℤ) ≠
        RatFunc.intDegree (toRF (b j)) % (f.natDegree : ℤ)) :
    LinearIndependent (RatFunc K) b := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set t := s.filter (fun j => g j ≠ 0) with ht
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hgi⟩
  have hsumt : (∑ j ∈ t, (g j • b j : Ez K f)) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hjs hjt
    have : g j = 0 := by
      by_contra hne
      exact hjt (Finset.mem_filter.mpr ⟨hjs, hne⟩)
    rw [this, zero_smul]
  have hterm : ∀ j ∈ t, (toRF (g j • b j : Ez K f)) ≠ 0 := by
    intro j hj
    have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [smul_Ez_eq]
    refine mul_ne_zero ?_ (hb0 j)
    intro h
    exact hgj ((substF_injective f hf.out) (by rw [h, map_zero]))
  have hinj : Set.InjOn (fun j => RatFunc.intDegree (toRF (g j • b j : Ez K f))) t := by
    intro j hj k hk hjk
    have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hgk : g k ≠ 0 := (Finset.mem_filter.mp hk).2
    simp only at hjk
    rw [intDegree_smul_Ez f hgj (hb0 j), intDegree_smul_Ez f hgk (hb0 k)] at hjk
    by_contra hne
    apply hmod j k hne
    have e1 := congrArg (fun x : ℤ => x % (f.natDegree : ℤ)) hjk
    simp only [Int.add_mul_emod_self_left] at e1
    exact e1
  obtain ⟨j, hj, hne, _, _⟩ := exists_intDegree_sum t ⟨i, hit⟩
    (fun j => (toRF (g j • b j : Ez K f))) hterm hinj
  apply hne
  have : (∑ j ∈ t, (toRF (g j • b j : Ez K f))) = toRF (∑ j ∈ t, (g j • b j : Ez K f)) := by
    rfl
  rw [this, hsumt]
  rfl

end AMS
