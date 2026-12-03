-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 6: Laurent truncation in K(x) (blueprint B8).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Laurent truncation of rational functions at infinity

Blueprint item B8 for Makar-Limanov's proof. In `K(x)` with `deg = RatFunc.intDegree`:

* `AMS.exists_lead_cancel`: for `φ ≠ 0` of degree `k`, some `c ∈ K` makes `φ - c x^k` zero or of
  degree `< k` (cancel the leading term);
* `AMS.exists_trunc`: for every `φ` and every bound `D` there is a Laurent polynomial
  `ℓ = ∑_{i ∈ s} c_i x^i` with all exponents in `[D, deg φ]` such that `φ - ℓ` is zero or has degree
  `< D`.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem intDegree_div_poly {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    RatFunc.intDegree (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) =
      (A.natDegree : ℤ) - B.natDegree := by
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hB),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]

/-- Two polynomials of the same degree and leading coefficient: the difference has smaller degree. -/
theorem natDegree_sub_lt_of_lead {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : A.natDegree = B.natDegree) (hl : A.leadingCoeff = B.leadingCoeff) (hAB : A - B ≠ 0) :
    (A - B).natDegree < A.natDegree := by
  have hdeg : A.degree = B.degree := by
    rw [degree_eq_natDegree hA, degree_eq_natDegree hB, hd]
  exact natDegree_lt_natDegree hAB (degree_sub_lt_left hdeg hA hl)

/-- Cancel the leading term of a nonzero rational function. -/
theorem exists_lead_cancel (φ : RatFunc K) (hφ : φ ≠ 0) :
    ∃ c : K, φ - RatFunc.C c * RatFunc.X ^ RatFunc.intDegree φ = 0 ∨
      RatFunc.intDegree (φ - RatFunc.C c * RatFunc.X ^ RatFunc.intDegree φ) <
        RatFunc.intDegree φ := by
  obtain ⟨p, hp⟩ : ∃ p, φ.num = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, φ.denom = q := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ RatFunc.num_ne_zero hφ
  have hq0 : q ≠ 0 := hq ▸ RatFunc.denom_ne_zero φ
  have hqm : q.Monic := hq ▸ RatFunc.monic_denom φ
  have hφpq : φ = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
    rw [← hp, ← hq, RatFunc.num_div_denom]
  have hk : RatFunc.intDegree φ = (p.natDegree : ℤ) - q.natDegree := by
    rw [← hp, ← hq]
    rfl
  have hc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hQ : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  refine ⟨p.leadingCoeff, ?_⟩
  rcases le_or_gt q.natDegree p.natDegree with hle | hlt
  · -- nonnegative degree `a`
    obtain ⟨a, ha⟩ : ∃ a : ℕ, p.natDegree = q.natDegree + a :=
      ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    have hkA : RatFunc.intDegree φ = (a : ℤ) := by
      rw [hk, ha]
      push_cast
      ring
    rw [hkA, zpow_natCast]
    have hψ : φ - RatFunc.C p.leadingCoeff * RatFunc.X ^ a =
        algebraMap K[X] (RatFunc K) (p - C p.leadingCoeff * X ^ a * q) /
          algebraMap K[X] (RatFunc K) q := by
      rw [hφpq]
      rw [map_sub, map_mul, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
    have hB0 : C p.leadingCoeff * X ^ a * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero _ X_ne_zero)) hq0
    have hBd : (C p.leadingCoeff * X ^ a * q).natDegree = p.natDegree := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero _ X_ne_zero)) hq0,
        natDegree_C_mul_X_pow _ _ hc0, ha, Nat.add_comm]
    have hBl : (C p.leadingCoeff * X ^ a * q).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow, hqm.leadingCoeff, mul_one]
    by_cases hr0 : p - C p.leadingCoeff * X ^ a * q = 0
    · left
      rw [hψ, hr0, map_zero, zero_div]
    · right
      rw [hψ, intDegree_div_poly hr0 hq0]
      have := natDegree_sub_lt_of_lead hp0 hB0 hBd.symm hBl.symm hr0
      omega
  · -- negative degree `-b`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, q.natDegree = p.natDegree + b :=
      ⟨_, (Nat.add_sub_cancel' hlt.le).symm⟩
    have hkB : RatFunc.intDegree φ = -(b : ℤ) := by
      rw [hk, hb]
      push_cast
      ring
    rw [hkB, zpow_neg, zpow_natCast]
    have hXb : (RatFunc.X : RatFunc K) ^ b ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have hψ : φ - RatFunc.C p.leadingCoeff * (RatFunc.X ^ b)⁻¹ =
        algebraMap K[X] (RatFunc K) (p * X ^ b - C p.leadingCoeff * q) /
          algebraMap K[X] (RatFunc K) (q * X ^ b) := by
      rw [hφpq]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
    have hA0 : p * X ^ b ≠ 0 := mul_ne_zero hp0 (pow_ne_zero _ X_ne_zero)
    have hB0 : C p.leadingCoeff * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0) hq0
    have hAd : (p * X ^ b).natDegree = q.natDegree := by
      rw [natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, hb]
    have hBd : (C p.leadingCoeff * q).natDegree = q.natDegree :=
      natDegree_C_mul hc0
    have hAl : (p * X ^ b).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_X_pow, mul_one]
    have hBl : (C p.leadingCoeff * q).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, hqm.leadingCoeff, mul_one]
    have hD0 : q * X ^ b ≠ 0 := mul_ne_zero hq0 (pow_ne_zero _ X_ne_zero)
    have hDd : (q * X ^ b).natDegree = q.natDegree + b := by
      rw [natDegree_mul hq0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    by_cases hr0 : p * X ^ b - C p.leadingCoeff * q = 0
    · left
      rw [hψ, hr0, map_zero, zero_div]
    · right
      rw [hψ, intDegree_div_poly hr0 hD0, hDd]
      have := natDegree_sub_lt_of_lead hA0 hB0 (hAd.trans hBd.symm) (hAl.trans hBl.symm) hr0
      rw [hAd] at this
      omega

/-- **Laurent truncation (B8).** For every `φ ∈ K(x)` and `D ∈ ℤ` there is a Laurent polynomial
`∑_{i ∈ s} c_i x^i`, all exponents in `[D, deg φ]`, with `φ - ∑ c_i x^i` zero or of degree `< D`. -/
theorem exists_trunc (D : ℤ) : ∀ (N : ℕ) (φ : RatFunc K), RatFunc.intDegree φ - D < N →
    ∃ (s : Finset ℤ) (c : ℤ → K), (∀ i ∈ s, D ≤ i ∧ i ≤ RatFunc.intDegree φ) ∧
      (φ - ∑ i ∈ s, RatFunc.C (c i) * RatFunc.X ^ i = 0 ∨
        RatFunc.intDegree (φ - ∑ i ∈ s, RatFunc.C (c i) * RatFunc.X ^ i) < D) := by
  intro N
  induction N with
  | zero =>
    intro φ hN
    refine ⟨∅, fun _ => 0, by simp, Or.inr ?_⟩
    rw [Finset.sum_empty, sub_zero]
    push_cast at hN
    omega
  | succ N ih =>
    intro φ hN
    by_cases hφ : φ = 0
    · exact ⟨∅, fun _ => 0, by simp, Or.inl (by rw [hφ, Finset.sum_empty, sub_zero])⟩
    by_cases hlt : RatFunc.intDegree φ < D
    · exact ⟨∅, fun _ => 0, by simp, Or.inr (by rw [Finset.sum_empty, sub_zero]; exact hlt)⟩
    obtain ⟨c0, hc0⟩ := exists_lead_cancel φ hφ
    rcases hc0 with h0 | hdeg
    · refine ⟨{RatFunc.intDegree φ}, fun _ => c0, ?_, Or.inl ?_⟩
      · intro i hi
        rw [Finset.mem_singleton] at hi
        rw [hi]
        exact ⟨by omega, le_refl _⟩
      · rw [Finset.sum_singleton]
        exact h0
    · by_cases hψ0 : φ - RatFunc.C c0 * RatFunc.X ^ RatFunc.intDegree φ = 0
      · refine ⟨{RatFunc.intDegree φ}, fun _ => c0, ?_, Or.inl ?_⟩
        · intro i hi
          rw [Finset.mem_singleton] at hi
          rw [hi]
          exact ⟨by omega, le_refl _⟩
        · rw [Finset.sum_singleton]
          exact hψ0
      obtain ⟨s', c', hs', happ⟩ :=
        ih (φ - RatFunc.C c0 * RatFunc.X ^ RatFunc.intDegree φ) (by push_cast at hN ⊢; omega)
      have hk' : RatFunc.intDegree φ ∉ s' := by
        intro hm
        have := (hs' _ hm).2
        omega
      refine ⟨insert (RatFunc.intDegree φ) s', Function.update c' (RatFunc.intDegree φ) c0, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with h | hi'
        · rw [h]
          exact ⟨by omega, le_refl _⟩
        · have := hs' i hi'
          exact ⟨this.1, by omega⟩
      · rw [Finset.sum_insert hk', Function.update_self]
        have hsum : ∑ i ∈ s', RatFunc.C (Function.update c' (RatFunc.intDegree φ) c0 i) * RatFunc.X ^ i =
            ∑ i ∈ s', RatFunc.C (c' i) * RatFunc.X ^ i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ RatFunc.intDegree φ := fun h => hk' (h ▸ hi)
          rw [Function.update_of_ne hne]
        rw [hsum]
        have hre : φ - (RatFunc.C c0 * RatFunc.X ^ RatFunc.intDegree φ +
            ∑ i ∈ s', RatFunc.C (c' i) * RatFunc.X ^ i) =
            φ - RatFunc.C c0 * RatFunc.X ^ RatFunc.intDegree φ -
              ∑ i ∈ s', RatFunc.C (c' i) * RatFunc.X ^ i := by
          ring
        rw [hre]
        exact happ

end AMS
