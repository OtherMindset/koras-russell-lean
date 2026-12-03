-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, AMS formalization, session 4, file 3. Written by Claude Sonnet 5.5: B13, `StdRepresentation` holds.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Adjoin.Basic
import KorasRussell.AMS.Core1
import KorasRussell.AMS.RepShape
import KorasRussell.AMS.Rep

/-!
# B13: the standard representation, unconditionally

`AMS.stdRepAt_of_zero`: for `g = 0` (`N = 1`, `m = 0`, so `a_0 = 1`), every nonzero element of `K[f, 0] = K[f]`
has degree `e · deg f`. With `AMS.stdRepAt_of_ne_zero` (B12) this gives `AMS.stdRepresentation_holds : StdRepresentation`.
-/

open Polynomial

universe u

namespace AMS

variable {K : Type*} [Field K]

/-- The `g = 0` case (SECOND_PASS G4). -/
theorem stdRepAt_of_zero (f : K[X]) (hn : 0 < f.natDegree) :
    StdRepAt K f 0 1 (fun _ => 0) := by
  intro h hh _
  have hsub : Algebra.adjoin K ({f, 0} : Set K[X]) ≤ Algebra.adjoin K ({f} : Set K[X]) := by
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl | hx
    · exact Algebra.subset_adjoin rfl
    · have : x = 0 := by simpa using hx
      rw [this]
      exact zero_mem _
  have h1 := hsub hh
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨p, rfl⟩ := h1
  refine ⟨p.natDegree, fun _ => 0, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [aSeq, gcdSeq]
    exact hn
  · simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero]
    show ((aeval f) p).natDegree = _
    rw [← Polynomial.comp_eq_aeval, natDegree_comp]

/-- **B13.** The algebraic core of Abhyankar–Moh–Suzuki (Makar-Limanov's Lemmas 1–6), characteristic 0. -/
theorem stdRepresentation_holds : StdRepresentation.{u} :=
  stdRepresentation_of_forall (fun K _ _ f g hf => by
    by_cases hg : g = 0
    · subst hg
      exact ⟨1, fun _ => 0, Nat.one_pos, by simp, stdRepAt_of_zero f hf⟩
    · exact stdRepAt_of_ne_zero f g hf hg)

end AMS
