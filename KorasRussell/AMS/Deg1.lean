-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 5: degrees in K(z) (blueprint B1, B2).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ring

/-!
# Degrees of rational functions: polynomials in `f`, and sums without cancellation

Blueprint items B1 and B2 for Makar-Limanov's proof, with `deg = RatFunc.intDegree` on `K(z)`:

* `AMS.intDegree_comp`: `deg p(f) = deg p · deg f`;
* `AMS.intDegree_mem_adjoin`: a nonzero element of `K(f) ⊆ K(z)` has degree divisible by `deg f`;
* `AMS.intDegree_add_of_lt`: if `deg y < deg x` then `x + y ≠ 0` and `deg (x + y) = deg x`;
* `AMS.exists_intDegree_sum`: a finite sum of nonzero terms with pairwise distinct degrees is nonzero
  and its degree is the largest degree of a term.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem intDegree_comp (f p : K[X]) :
    RatFunc.intDegree (algebraMap K[X] (RatFunc K) (p.comp f)) =
      ((p.natDegree * f.natDegree : ℕ) : ℤ) := by
  rw [RatFunc.intDegree_polynomial, natDegree_comp]

theorem aeval_algebraMap_rf (f r : K[X]) :
    aeval (algebraMap K[X] (RatFunc K) f) r = algebraMap K[X] (RatFunc K) (r.comp f) := by
  rw [comp_eq_aeval, ← IsScalarTower.toAlgHom_apply K K[X] (RatFunc K),
    ← IsScalarTower.toAlgHom_apply K K[X] (RatFunc K), aeval_algHom_apply]

/-- A nonzero element of `K(f) ⊆ K(z)` has degree `deg f · k` for some integer `k`. -/
theorem intDegree_mem_adjoin (f : K[X]) {φ : RatFunc K}
    (hφ : φ ∈ IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) f}) (h0 : φ ≠ 0) :
    ∃ k : ℤ, RatFunc.intDegree φ = (f.natDegree : ℤ) * k := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K φ).mp hφ
  rw [aeval_algebraMap_rf, aeval_algebraMap_rf] at h0 ⊢
  have hs : algebraMap K[X] (RatFunc K) (s.comp f) ≠ 0 := by
    intro h
    rw [h, div_zero] at h0
    exact h0 rfl
  have hr : algebraMap K[X] (RatFunc K) (r.comp f) ≠ 0 := by
    intro h
    rw [h, zero_div] at h0
    exact h0 rfl
  refine ⟨(r.natDegree : ℤ) - s.natDegree, ?_⟩
  rw [RatFunc.intDegree_div hr hs, intDegree_comp, intDegree_comp]
  push_cast
  ring

/-- No cancellation between terms of different degrees. -/
theorem intDegree_add_of_lt {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : RatFunc.intDegree y < RatFunc.intDegree x) :
    x + y ≠ 0 ∧ RatFunc.intDegree (x + y) = RatFunc.intDegree x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := (neg_eq_of_add_eq_zero_right h0).symm
    rw [hyx, RatFunc.intDegree_neg] at h
    exact lt_irrefl _ h
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · have h1 := RatFunc.intDegree_add_le hy hxy
    rw [max_eq_left h.le] at h1
    exact h1
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    have hsum : x + y + -y ≠ 0 := by
      rw [add_neg_cancel_right]
      exact hx
    have h1 := RatFunc.intDegree_add_le hny hsum
    rw [add_neg_cancel_right, RatFunc.intDegree_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

/-- A finite sum of terms of degree `< D` is zero or has degree `< D`. -/
theorem sum_eq_zero_or_intDegree_lt {ι : Type*} (s : Finset ι) (b : ι → RatFunc K) (D : ℤ)
    (hb : ∀ i ∈ s, b i ≠ 0 → RatFunc.intDegree (b i) < D) :
    (∑ i ∈ s, b i) = 0 ∨ RatFunc.intDegree (∑ i ∈ s, b i) < D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    left
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ih' := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    by_cases hS : ∑ i ∈ s, b i = 0
    · rw [hS, add_zero]
      by_cases hba : b a = 0
      · left
        exact hba
      · right
        exact hb a (Finset.mem_insert_self a s) hba
    · rcases ih' with h | h
      · exact absurd h hS
      by_cases htot : b a + ∑ i ∈ s, b i = 0
      · left
        exact htot
      · right
        by_cases hba : b a = 0
        · rw [hba, zero_add]
          exact h
        · have hle := RatFunc.intDegree_add_le hS htot
          exact lt_of_le_of_lt hle (max_lt (hb a (Finset.mem_insert_self a s) hba) h)

/-- **No cancellation (B2).** A finite nonempty sum of nonzero rational functions whose degrees
are pairwise distinct is nonzero, and its degree is that of a term of largest degree. -/
theorem exists_intDegree_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (b : ι → RatFunc K)
    (hb : ∀ i ∈ s, b i ≠ 0) (hinj : Set.InjOn (fun i => RatFunc.intDegree (b i)) s) :
    ∃ i ∈ s, (∑ j ∈ s, b j) ≠ 0 ∧ RatFunc.intDegree (∑ j ∈ s, b j) = RatFunc.intDegree (b i) ∧
      ∀ j ∈ s, RatFunc.intDegree (b j) ≤ RatFunc.intDegree (b i) := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => RatFunc.intDegree (b i)) hs
  have hlt : ∀ j ∈ s.erase i, b j ≠ 0 → RatFunc.intDegree (b j) < RatFunc.intDegree (b i) := by
    intro j hj _
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    rcases lt_or_eq_of_le (hmax j hjs) with h | h
    · exact h
    · exact absurd (hinj hjs hi h) hji
  refine ⟨i, hi, ?_⟩
  rw [← Finset.add_sum_erase s b hi]
  by_cases hS : ∑ j ∈ s.erase i, b j = 0
  · rw [hS, add_zero]
    exact ⟨hb i hi, rfl, hmax⟩
  · rcases sum_eq_zero_or_intDegree_lt (s.erase i) b _ hlt with h | h
    · exact absurd h hS
    · obtain ⟨h1, h2⟩ := intDegree_add_of_lt (hb i hi) hS h
      exact ⟨h1, h2, hmax⟩

end AMS
