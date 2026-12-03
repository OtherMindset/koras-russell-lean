-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 3: algebraic embedding form from the geometric one.
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Abhyankar–Moh–Suzuki: `K[X₀,X₁]/(F) ≅ K[T]` makes `F` a variable

`AMS.embedding_of_lineEmbedding : AMSLineEmbedding → AMSEmbedding`. From an isomorphism
`K[X₀,X₁]/(F) ≅ K[T]` we get a surjection `φ` with kernel `(F)`; the geometric form gives an
automorphism `σ` with `φ ∘ σ = (X₀ ↦ T, X₁ ↦ 0)`, whose kernel is `(X₁)` (`AMS.mem_span_X1_iff`).
So `(F) = (σ X₁)`, `F = r • σ X₁` with `r ∈ Kˣ` (units of `K[X₀,X₁]` are constants), and
`σ ∘ (X₀ ↦ r X₁, X₁ ↦ X₀)` sends `X₀` to `F`.

The two propositions are repeated verbatim from `AMS_Core1.lean`, so this file stands alone.
-/

open Polynomial

universe u

namespace AMS

/-- **Abhyankar–Moh–Suzuki, embedding form, algebraic version (characteristic 0).** If
`K[X₀, X₁] ⧸ (F) ≅ K[T]` as `K`-algebras, then some `K`-algebra automorphism of `K[X₀, X₁]`
sends `X₀` to `F`. In particular `F` is a variable: `F` and `σ X₁` generate `K[X₀, X₁]`. -/
def AMSEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (F : MvPolynomial (Fin 2) K),
    Nonempty ((MvPolynomial (Fin 2) K ⧸ Ideal.span ({F} : Set (MvPolynomial (Fin 2) K))) ≃ₐ[K] K[X]) →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K, σ (MvPolynomial.X 0) = F

/-- **Abhyankar–Moh–Suzuki, embedding form, geometric version (characteristic 0).** Every closed
embedding `𝔸¹ → 𝔸²`, i.e. every surjective `K`-algebra map `φ : K[X₀, X₁] → K[T]`, is the line
`t ↦ (t, 0)` in suitable coordinates: there is an automorphism `σ` of `K[X₀, X₁]` with
`φ (σ X₀) = T` and `φ (σ X₁) = 0`. -/
def AMSLineEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (φ : MvPolynomial (Fin 2) K →ₐ[K] K[X]),
    Function.Surjective φ →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        φ (σ (MvPolynomial.X 0)) = X ∧ φ (σ (MvPolynomial.X 1)) = 0

section

variable {K : Type u} [Field K]

/-- The line `X₀ ↦ T, X₁ ↦ 0`. -/
noncomputable def lineMap : MvPolynomial (Fin 2) K →ₐ[K] K[X] := MvPolynomial.aeval ![X, 0]

/-- `T ↦ X₀`. -/
noncomputable def lineInc : K[X] →ₐ[K] MvPolynomial (Fin 2) K := aeval (MvPolynomial.X 0)

theorem lineMap_X0 : lineMap (K := K) (MvPolynomial.X 0) = X := by
  simp [lineMap]

theorem lineMap_X1 : lineMap (K := K) (MvPolynomial.X 1) = 0 := by
  simp [lineMap]

/-- Every `P` is congruent modulo `X₁` to `P(X₀, 0)`, written as `lineInc (lineMap P)`. -/
theorem sub_lineInc_mem (P : MvPolynomial (Fin 2) K) :
    P - lineInc (lineMap P) ∈ Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, AlgHom.commutes, MvPolynomial.algebraMap_eq, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [lineMap_X0, show lineInc (K := K) X = MvPolynomial.X 0 by simp [lineInc], ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    · rw [lineMap_X1, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- The kernel of the line `X₀ ↦ T, X₁ ↦ 0` is `(X₁)`. -/
theorem mem_span_X1_iff (P : MvPolynomial (Fin 2) K) :
    P ∈ Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K)) ↔ lineMap P = 0 := by
  constructor
  · intro hP
    rw [Ideal.mem_span_singleton] at hP
    obtain ⟨Q, rfl⟩ := hP
    rw [map_mul, lineMap_X1, zero_mul]
  · intro hP
    have h := sub_lineInc_mem P
    rwa [hP, map_zero, sub_zero] at h

/-- `(X₀ ↦ r X₁, X₁ ↦ X₀)` for `r ≠ 0`. -/
noncomputable def swapScale (r : K) (hr : r ≠ 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![r • MvPolynomial.X 1, MvPolynomial.X 0])
    (MvPolynomial.aeval ![MvPolynomial.X 1, r⁻¹ • MvPolynomial.X 0])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [smul_smul, hr])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [smul_smul, hr])

theorem swapScale_X0 (r : K) (hr : r ≠ 0) :
    swapScale r hr (MvPolynomial.X 0) = r • MvPolynomial.X 1 := by
  simp [swapScale]

end

/-- **The geometric embedding form implies the algebraic one.** -/
theorem embedding_of_lineEmbedding (hL : AMSLineEmbedding.{u}) : AMSEmbedding.{u} := by
  intro K _ _ F ⟨e⟩
  -- the surjection with kernel `(F)`
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {F}
  let φ : MvPolynomial (Fin 2) K →ₐ[K] K[X] := (e : _ →ₐ[K] K[X]).comp (Ideal.Quotient.mkₐ K I)
  have hφ : ∀ x, φ x = e (Ideal.Quotient.mk I x) := fun x => rfl
  have hker : ∀ x, φ x = 0 ↔ x ∈ I := by
    intro x
    rw [hφ, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, hφ x⟩
  obtain ⟨σ, hσ0, hσ1⟩ := hL K φ hsurj
  -- `φ ∘ σ` is the line
  have hline : φ.comp (σ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) = lineMap := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · show φ (σ (MvPolynomial.X 0)) = lineMap (MvPolynomial.X 0)
      rw [lineMap_X0, hσ0]
    · show φ (σ (MvPolynomial.X 1)) = lineMap (MvPolynomial.X 1)
      rw [lineMap_X1, hσ1]
  have hline' : ∀ P, φ (σ P) = lineMap P := fun P => by
    rw [← hline]
    rfl
  -- `F ∣ σ X₁`
  have hd1 : F ∣ σ (MvPolynomial.X 1) := by
    rw [← Ideal.mem_span_singleton]
    exact (hker _).mp hσ1
  -- `σ X₁ ∣ F`
  have hd2 : σ (MvPolynomial.X 1) ∣ F := by
    have hFI : F ∈ I := Ideal.subset_span rfl
    have h0 : lineMap (σ.symm F) = 0 := by
      rw [← hline', AlgEquiv.apply_symm_apply]
      exact (hker F).mpr hFI
    rw [← mem_span_X1_iff, Ideal.mem_span_singleton] at h0
    obtain ⟨Q, hQ⟩ := h0
    refine ⟨σ Q, ?_⟩
    rw [← map_mul, ← hQ, AlgEquiv.apply_symm_apply]
  -- so `F = r • σ X₁` with `r ≠ 0`
  have hσX1 : σ (MvPolynomial.X 1) ≠ 0 := by
    intro h
    exact MvPolynomial.X_ne_zero 1 (σ.injective (h.trans (map_zero σ).symm))
  obtain ⟨A, hA⟩ := hd1
  obtain ⟨B, hB⟩ := hd2
  have hBA : B * A = 1 := by
    have h1 : σ (MvPolynomial.X 1) * 1 = σ (MvPolynomial.X 1) * (B * A) := by
      rw [mul_one, ← mul_assoc, ← hB, ← hA]
    exact (mul_left_cancel₀ hσX1 h1).symm
  have hBu : IsUnit B := IsUnit.of_mul_eq_one A hBA
  obtain ⟨r, hr, hBr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hBu
  have hr0 : r ≠ 0 := hr.ne_zero
  refine ⟨(swapScale r hr0).trans σ, ?_⟩
  show σ (swapScale r hr0 (MvPolynomial.X 0)) = F
  rw [swapScale_X0, map_smul, MvPolynomial.smul_eq_C_mul, hB, hBr, mul_comm]

end AMS
