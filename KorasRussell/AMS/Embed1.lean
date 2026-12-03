-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 2: embedding form from the epimorphism form.
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Abhyankar–Moh–Suzuki: the embedding form from the epimorphism form

`AMS.lineEmbedding_of_epimorphism : AMSEpimorphism → AMSLineEmbedding`: if the epimorphism form
holds, every surjective `K`-algebra map `φ : K[X₀, X₁] → K[T]` (a closed embedding `𝔸¹ → 𝔸²`)
becomes `X₀ ↦ T, X₁ ↦ 0` after an automorphism of `K[X₀, X₁]`. The proof is the classical
degree reduction: while both `φ X₀`, `φ X₁` are nonconstant, one degree divides the other
(epimorphism form), and a triangular automorphism `X₁ ↦ X₁ - c X₀^k` (or `X₀ ↦ X₀ - c X₁^k`)
lowers the sum of the degrees; when one is constant the other has degree one and an affine
automorphism finishes.

The two propositions are repeated from `AMS_Core1.lean` (same text), so this file stands alone.
-/

open Polynomial

universe u

namespace AMS

/-- **Abhyankar–Moh–Suzuki, epimorphism form (characteristic 0).** If `K` is a field of
characteristic zero and `f g : K[X]` generate `K[X]` as a `K`-algebra (`K[f, g] = K[X]`), then
`natDegree f ∣ natDegree g` or `natDegree g ∣ natDegree f`. -/
def AMSEpimorphism : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f g : K[X]),
    Algebra.adjoin K ({f, g} : Set K[X]) = ⊤ →
      f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree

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

/-! ## One step of degree reduction -/

/-- If `1 ≤ deg p` divides `deg q ≥ 1`, then `q - c p^k` has smaller degree for suitable `c, k`. -/
theorem exists_reduce (p q : K[X]) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hdvd : p.natDegree ∣ q.natDegree) :
    ∃ (c : K) (k : ℕ), (q - C c * p ^ k).natDegree < q.natDegree := by
  obtain ⟨k, hk⟩ := hdvd
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hc : q.leadingCoeff / p.leadingCoeff ^ k ≠ 0 := div_ne_zero hlq (pow_ne_zero _ hlp)
  refine ⟨q.leadingCoeff / p.leadingCoeff ^ k, k, ?_⟩
  have hr0 : C (q.leadingCoeff / p.leadingCoeff ^ k) * p ^ k ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hp0)
  have hnat : (C (q.leadingCoeff / p.leadingCoeff ^ k) * p ^ k).natDegree = q.natDegree := by
    rw [natDegree_C_mul hc, natDegree_pow, hk, Nat.mul_comm]
  have hlc : (C (q.leadingCoeff / p.leadingCoeff ^ k) * p ^ k).leadingCoeff = q.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, div_mul_cancel₀ _ (pow_ne_zero _ hlp)]
  have hdeg : q.degree = (C (q.leadingCoeff / p.leadingCoeff ^ k) * p ^ k).degree := by
    rw [degree_eq_natDegree hq0, degree_eq_natDegree hr0, hnat]
  have hlt := degree_sub_lt_left hdeg hq0 hlc.symm
  by_cases hz : q - C (q.leadingCoeff / p.leadingCoeff ^ k) * p ^ k = 0
  · rw [hz, natDegree_zero]
    exact hq
  · exact natDegree_lt_natDegree hz hlt

/-! ## Some automorphisms of `K[X₀, X₁]` -/

/-- The triangular automorphism `X₀ ↦ X₀, X₁ ↦ X₁ + P(X₀)`. -/
noncomputable def shear1 (P : K[X]) : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + aeval (MvPolynomial.X 0) P])
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - aeval (MvPolynomial.X 0) P])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [← aeval_algHom_apply])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [← aeval_algHom_apply])

/-- The triangular automorphism `X₀ ↦ X₀ + P(X₁), X₁ ↦ X₁`. -/
noncomputable def shear0 (P : K[X]) : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + aeval (MvPolynomial.X 1) P, MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - aeval (MvPolynomial.X 1) P, MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [← aeval_algHom_apply])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [← aeval_algHom_apply])

/-- The swap `X₀ ↔ X₁`. -/
noncomputable def swapAut : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.renameEquiv K (Equiv.swap 0 1)

/-- The affine automorphism `X₀ ↦ b⁻¹ (X₁ - c), X₁ ↦ X₀ - a` (for `b ≠ 0`). -/
noncomputable def affAut (a b c : K) (hb : b ≠ 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![b⁻¹ • (MvPolynomial.X 1 - MvPolynomial.C c),
      MvPolynomial.X 0 - MvPolynomial.C a])
    (MvPolynomial.aeval ![MvPolynomial.X 1 + MvPolynomial.C a,
      b • MvPolynomial.X 0 + MvPolynomial.C c])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [smul_smul, hb, smul_sub])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [smul_smul, hb, smul_sub])

theorem shear1_X0 (P : K[X]) : shear1 P (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [shear1]

theorem shear1_X1 (P : K[X]) :
    shear1 P (MvPolynomial.X 1) = MvPolynomial.X 1 + aeval (MvPolynomial.X 0) P := by
  simp [shear1]

theorem shear0_X0 (P : K[X]) :
    shear0 P (MvPolynomial.X 0) = MvPolynomial.X 0 + aeval (MvPolynomial.X 1) P := by
  simp [shear0]

theorem shear0_X1 (P : K[X]) : shear0 P (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shear0]

theorem swapAut_X0 : swapAut (K := K) (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapAut]

theorem swapAut_X1 : swapAut (K := K) (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapAut]

theorem affAut_X0 (a b c : K) (hb : b ≠ 0) :
    affAut a b c hb (MvPolynomial.X 0) = b⁻¹ • (MvPolynomial.X 1 - MvPolynomial.C c) := by
  simp [affAut]

theorem affAut_X1 (a b c : K) (hb : b ≠ 0) :
    affAut a b c hb (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.C a := by
  simp [affAut]

/-! ## Surjective maps `K[X₀, X₁] → K[T]` -/

/-- A surjective `φ : K[X₀, X₁] → K[T]` sends `X₀, X₁` to generators of `K[T]`. -/
theorem adjoin_eq_top_of_surjective (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X])
    (hψ : Function.Surjective ψ) :
    Algebra.adjoin K ({ψ (MvPolynomial.X 0), ψ (MvPolynomial.X 1)} : Set K[X]) = ⊤ := by
  rw [eq_top_iff]
  intro y hy
  clear hy
  obtain ⟨P, rfl⟩ := hψ y
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp

/-- Composing a surjective map with an automorphism keeps it surjective. -/
theorem surjective_comp (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (hψ : Function.Surjective ψ)
    (τ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    Function.Surjective (ψ.comp τ.toAlgHom) := by
  intro y
  obtain ⟨x, hx⟩ := hψ y
  refine ⟨τ.symm x, ?_⟩
  show ψ (τ (τ.symm x)) = y
  rw [AlgEquiv.apply_symm_apply, hx]

/-- If `K[p, q] = K[T]` with `p` constant, then `q` has degree one. -/
theorem natDegree_eq_one_of_adjoin {p q : K[X]} (hp : p.natDegree = 0)
    (h : Algebra.adjoin K ({p, q} : Set K[X]) = ⊤) : q.natDegree = 1 := by
  have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp
  have hsub : Algebra.adjoin K ({p, q} : Set K[X]) ≤ Algebra.adjoin K {q} := by
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [hpC]
      have hCa : (C (x.coeff 0) : K[X]) = algebraMap K K[X] (x.coeff 0) := by simp
      rw [hCa]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
  have hX0 : (X : K[X]) ∈ Algebra.adjoin K ({p, q} : Set K[X]) := by
    rw [h]
    exact Algebra.mem_top
  have hX := hsub hX0
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hX
  obtain ⟨r, hr⟩ := hX
  have h1 : (r.comp q).natDegree = 1 := by
    rw [comp_eq_aeval, hr, natDegree_X]
  rw [natDegree_comp] at h1
  exact Nat.eq_one_of_mul_eq_one_left h1

/-- Base case: if `ψ X₀` is constant, an affine automorphism puts `ψ` in the form `(T, 0)`. -/
theorem line_of_const (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (hψ : Function.Surjective ψ)
    (h0 : (ψ (MvPolynomial.X 0)).natDegree = 0) :
    ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      ψ (σ (MvPolynomial.X 0)) = X ∧ ψ (σ (MvPolynomial.X 1)) = 0 := by
  have hadj := adjoin_eq_top_of_surjective ψ hψ
  obtain ⟨p, hp⟩ : ∃ p, ψ (MvPolynomial.X 0) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, ψ (MvPolynomial.X 1) = q := ⟨_, rfl⟩
  rw [hp] at h0
  rw [hp, hq] at hadj
  have h1 := natDegree_eq_one_of_adjoin h0 hadj
  obtain ⟨a, ha⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
  obtain ⟨b, c, hbc⟩ : ∃ b c, q = C b * X + C c :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one h1.le⟩
  have hb : b ≠ 0 := by
    rintro rfl
    rw [hbc, C_0, zero_mul, zero_add, natDegree_C] at h1
    omega
  refine ⟨affAut a b c hb, ?_, ?_⟩
  · rw [affAut_X0, map_smul, map_sub, MvPolynomial.algHom_C, hq, hbc, Polynomial.algebraMap_eq,
      add_sub_cancel_right, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul]
  · rw [affAut_X1, map_sub, MvPolynomial.algHom_C, hp, ha, Polynomial.algebraMap_eq, sub_self]

/-- The effect of `shear1 (-(c X^k))` on a map `ψ`. -/
theorem comp_shear1_X1 (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (c : K) (k : ℕ) :
    (ψ.comp (shear1 (-(C c * X ^ k))).toAlgHom) (MvPolynomial.X 1) =
      ψ (MvPolynomial.X 1) - C c * ψ (MvPolynomial.X 0) ^ k := by
  show ψ (shear1 (-(C c * X ^ k)) (MvPolynomial.X 1)) = _
  rw [shear1_X1, map_add, ← aeval_algHom_apply, ← comp_eq_aeval, neg_comp, mul_comp, C_comp,
    X_pow_comp, ← sub_eq_add_neg]

theorem comp_shear1_X0 (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (P : K[X]) :
    (ψ.comp (shear1 P).toAlgHom) (MvPolynomial.X 0) = ψ (MvPolynomial.X 0) := by
  show ψ (shear1 P (MvPolynomial.X 0)) = _
  rw [shear1_X0]

/-- The effect of `shear0 (-(c X^k))` on a map `ψ`. -/
theorem comp_shear0_X0 (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (c : K) (k : ℕ) :
    (ψ.comp (shear0 (-(C c * X ^ k))).toAlgHom) (MvPolynomial.X 0) =
      ψ (MvPolynomial.X 0) - C c * ψ (MvPolynomial.X 1) ^ k := by
  show ψ (shear0 (-(C c * X ^ k)) (MvPolynomial.X 0)) = _
  rw [shear0_X0, map_add, ← aeval_algHom_apply, ← comp_eq_aeval, neg_comp, mul_comp, C_comp,
    X_pow_comp, ← sub_eq_add_neg]

theorem comp_shear0_X1 (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) (P : K[X]) :
    (ψ.comp (shear0 P).toAlgHom) (MvPolynomial.X 1) = ψ (MvPolynomial.X 1) := by
  show ψ (shear0 P (MvPolynomial.X 1)) = _
  rw [shear0_X1]

theorem comp_swapAut_X0 (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]) :
    (ψ.comp (swapAut (K := K)).toAlgHom) (MvPolynomial.X 0) = ψ (MvPolynomial.X 1) := by
  show ψ (swapAut (MvPolynomial.X 0)) = _
  rw [swapAut_X0]

end

/-! ## The reduction -/

/-- **The epimorphism form implies the embedding form** (geometric version). -/
theorem lineEmbedding_of_epimorphism (hE : AMSEpimorphism.{u}) : AMSLineEmbedding.{u} := by
  intro K _ _ φ hφ
  suffices H : ∀ (N : ℕ) (ψ : MvPolynomial (Fin 2) K →ₐ[K] K[X]), Function.Surjective ψ →
      (ψ (MvPolynomial.X 0)).natDegree + (ψ (MvPolynomial.X 1)).natDegree ≤ N →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        ψ (σ (MvPolynomial.X 0)) = X ∧ ψ (σ (MvPolynomial.X 1)) = 0 from
    H _ φ hφ le_rfl
  intro N
  induction N with
  | zero =>
    intro ψ hψ hN
    exact line_of_const ψ hψ (by omega)
  | succ N ih =>
    intro ψ hψ hN
    by_cases h0 : (ψ (MvPolynomial.X 0)).natDegree = 0
    · exact line_of_const ψ hψ h0
    by_cases h1 : (ψ (MvPolynomial.X 1)).natDegree = 0
    · obtain ⟨σ, hσ0, hσ1⟩ := line_of_const (ψ.comp (swapAut (K := K)).toAlgHom)
        (surjective_comp ψ hψ swapAut) (by rw [comp_swapAut_X0]; exact h1)
      exact ⟨σ.trans swapAut, hσ0, hσ1⟩
    have hadj := adjoin_eq_top_of_surjective ψ hψ
    rcases hE K _ _ hadj with hdvd | hdvd
    · obtain ⟨c, k, hlt⟩ := exists_reduce _ _ (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1) hdvd
      obtain ⟨σ, hσ0, hσ1⟩ := ih (ψ.comp (shear1 (-(C c * X ^ k))).toAlgHom)
        (surjective_comp ψ hψ _) (by rw [comp_shear1_X0, comp_shear1_X1]; omega)
      exact ⟨σ.trans (shear1 (-(C c * X ^ k))), hσ0, hσ1⟩
    · obtain ⟨c, k, hlt⟩ := exists_reduce _ _ (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h0) hdvd
      obtain ⟨σ, hσ0, hσ1⟩ := ih (ψ.comp (shear0 (-(C c * X ^ k))).toAlgHom)
        (surjective_comp ψ hψ _) (by rw [comp_shear0_X0, comp_shear0_X1]; omega)
      exact ⟨σ.trans (shear0 (-(C c * X ^ k))), hσ0, hσ1⟩

end AMS
