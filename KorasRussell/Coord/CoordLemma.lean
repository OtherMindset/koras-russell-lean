-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# A coordinate of X × A¹ has no critical point (Koras–Russell cylinder, LINW census)

`R = x + x²y + z² + t³` in `K[x, y, z, t, w]` (variables `X 0, …, X 4`), and
`CylRing K = K[x, y, z, t, w] ⧸ (R)` is the coordinate ring of `X × A¹`, where `X` is the
Russell cubic. A polynomial `a` is a *coordinate* (`IsCoord a`) if its class in `CylRing K`
is the image of a variable under some `K`-algebra isomorphism `K[u₀, u₁, u₂, u₃] ≃ CylRing K`.

* `coordinate_has_no_critical_point`: if `a` is a coordinate, there is no point `p` of
  `R = 0` and scalar `c` with `∇a(p) = c · ∇R(p)` (any field `K`).
* `linw_not_isCoord`: the same for `a = l₀ + w·l₁` (`l₀, l₁` linear in `x, y, z, t`),
  with the partial derivatives worked out once, so that a certificate only has to supply
  scalars `x, y, z, t, w, c` satisfying six scalar equations.
* `linw_origin_not_isCoord`: the origin family (critical point `(0, 0, 0, 0, w₀)`).
* `LinwCrit.of_affine`, `LinwCrit.zflip`, `LinwCrit.orbit_not_isCoord`: the scalar
  critical-point equations move along `a ↦ κa`, `w ↦ νw + μ` and `z ↦ −z`, so one
  certificate covers the whole orbit of its pair `(l0, l1)`.

Proof of the main lemma: `D = θ ∘ ∂/∂uᵢ ∘ θ⁻¹` is a `K`-derivation of `CylRing K` with
`D(θ uᵢ) = 1`. Composing with the quotient map and evaluation at `p` (well defined since
`R(p) = 0`) gives a point derivation `ψ` of `K[x, y, z, t, w]` at `p` with `ψ(a) = 1` and
`ψ(R) = 0`. A point derivation satisfies `ψ(F) = Σⱼ ∂ⱼF(p)·ψ(Xⱼ)`, so
`1 = Σⱼ ∂ⱼa(p)·ψ(Xⱼ) = c·Σⱼ ∂ⱼR(p)·ψ(Xⱼ) = c·ψ(R) = 0`.

Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5.
-/

noncomputable section

open MvPolynomial

namespace KorasRussell

/-! ## Point derivations of a polynomial ring -/

/-- A point derivation at `p` (a function `ψ` with `ψ(C a) = 0`, additive, and
`ψ(FG) = F(p)ψ(G) + G(p)ψ(F)`) is determined by its values on the variables:
`ψ F = Σⱼ (∂F/∂Xⱼ)(p) · ψ(Xⱼ)`. -/
theorem pointDerivation_eq_sum {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (p : σ → K) (ψ : MvPolynomial σ K → K)
    (hC : ∀ a, ψ (C a) = 0) (hadd : ∀ F G, ψ (F + G) = ψ F + ψ G)
    (hmul : ∀ F G, ψ (F * G) = eval p F * ψ G + eval p G * ψ F) (F : MvPolynomial σ K) :
    ψ F = ∑ j, eval p (pderiv j F) * ψ (X j) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [hC]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [pderiv_C, map_zero, zero_mul]
  | add F G hF hG =>
    rw [hadd, hF, hG, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_add, add_mul]
  | mul_X F n hF =>
    have hs : ∑ j, eval p F * eval p (pderiv j (X n : MvPolynomial σ K)) * ψ (X j)
        = eval p F * ψ (X n) := by
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
      · rw [pderiv_X_self, map_one, mul_one]
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, zero_mul]
    have hsplit : ∀ j, eval p (pderiv j (F * X n)) * ψ (X j)
        = p n * (eval p (pderiv j F) * ψ (X j))
          + eval p F * eval p (pderiv j (X n : MvPolynomial σ K)) * ψ (X j) := by
      intro j
      simp only [pderiv_mul, map_add, map_mul, eval_X]
      ring
    rw [hmul, hF, eval_X, Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      hs, ← Finset.mul_sum]
    ring

/-! ## The Russell cubic and its cylinder -/

/-- The Russell cubic `R = x + x²y + z² + t³`, with `x, y, z, t, w = X 0, …, X 4`. -/
def russell (K : Type*) [Field K] : MvPolynomial (Fin 5) K :=
  X 0 + X 0 ^ 2 * X 1 + X 2 ^ 2 + X 3 ^ 3

/-- The coordinate ring `K[x, y, z, t, w] ⧸ (R)` of `X × A¹`. -/
abbrev CylRing (K : Type*) [Field K] : Type _ :=
  MvPolynomial (Fin 5) K ⧸ Ideal.span {russell K}

variable {K : Type*} [Field K]

/-- `a` is a coordinate of `X × A¹`: its class in `CylRing K` is `θ (X i)` for some
`K`-algebra isomorphism `θ : K[u₀, u₁, u₂, u₃] ≃ CylRing K` and some variable `uᵢ`. -/
def IsCoord (a : MvPolynomial (Fin 5) K) : Prop :=
  ∃ (θ : MvPolynomial (Fin 4) K ≃ₐ[K] CylRing K) (i : Fin 4),
    Ideal.Quotient.mk (Ideal.span {russell K}) a = θ (X i)

/-- The tangent vector behind the main lemma: if `a` is a coordinate (via `θ`, `i`) and
`R(p) = 0`, there is `d : K⁵` with `Σⱼ ∂ⱼa(p) dⱼ = 1` and `Σⱼ ∂ⱼR(p) dⱼ = 0`. -/
theorem coord_tangent (θ : MvPolynomial (Fin 4) K ≃ₐ[K] CylRing K) (i : Fin 4)
    (a : MvPolynomial (Fin 5) K)
    (ha : Ideal.Quotient.mk (Ideal.span {russell K}) a = θ (X i))
    (p : Fin 5 → K) (hp : eval p (russell K) = 0) :
    ∃ d : Fin 5 → K, ∑ j, eval p (pderiv j a) * d j = 1 ∧
      ∑ j, eval p (pderiv j (russell K)) * d j = 0 := by
  have hI : ∀ b ∈ Ideal.span {russell K}, eval p b = 0 := by
    intro b hb
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_mul, hp, mul_zero]
  -- evaluation at `p` on the quotient
  obtain ⟨ev, hev⟩ : ∃ ev : CylRing K →+* K,
      ∀ F, ev (Ideal.Quotient.mk (Ideal.span {russell K}) F) = eval p F :=
    ⟨Ideal.Quotient.lift (Ideal.span {russell K}) (eval p) hI, fun _ => rfl⟩
  -- the point derivation `ψ = ev ∘ θ ∘ ∂/∂uᵢ ∘ θ⁻¹ ∘ mk`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin 5) K → K, ∀ F,
      ψ F = ev (θ (pderiv i (θ.symm (Ideal.Quotient.mk (Ideal.span {russell K}) F)))) :=
    ⟨fun F => ev (θ (pderiv i (θ.symm (Ideal.Quotient.mk (Ideal.span {russell K}) F)))),
      fun _ => rfl⟩
  have hmkC : ∀ r : K,
      Ideal.Quotient.mk (Ideal.span {russell K}) (C r) = algebraMap K (CylRing K) r := by
    intro r
    rfl
  have hC : ∀ r : K, ψ (C r) = 0 := by
    intro r
    rw [hψ, hmkC, AlgEquiv.commutes, Derivation.map_algebraMap]
    simp only [map_zero]
  have hadd : ∀ F G, ψ (F + G) = ψ F + ψ G := by
    intro F G
    simp only [hψ, map_add]
  have hmul : ∀ F G, ψ (F * G) = eval p F * ψ G + eval p G * ψ F := by
    intro F G
    simp only [hψ, map_mul, pderiv_mul, map_add, AlgEquiv.apply_symm_apply, hev]
    ring
  have h1 : ψ a = 1 := by
    rw [hψ, ha, AlgEquiv.symm_apply_apply, pderiv_X_self]
    simp only [map_one]
  have h0 : ψ (russell K) = 0 := by
    rw [hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (russell K))]
    simp only [map_zero]
  refine ⟨fun j => ψ (X j), ?_, ?_⟩
  · exact (pointDerivation_eq_sum p ψ hC hadd hmul a).symm.trans h1
  · exact (pointDerivation_eq_sum p ψ hC hadd hmul (russell K)).symm.trans h0

/-- **A coordinate of `X × A¹` has no critical point.** Let `θ : K[u₀, …, u₃] ≃ₐ[K] CylRing K`
and let `a` represent `θ(uᵢ)`. Then there is no point `p` with `R(p) = 0` and scalar `c` with
`(∂a/∂Xⱼ)(p) = c · (∂R/∂Xⱼ)(p)` for all five `j`. Any field `K`. -/
theorem coordinate_has_no_critical_point (θ : MvPolynomial (Fin 4) K ≃ₐ[K] CylRing K)
    (i : Fin 4) (a : MvPolynomial (Fin 5) K)
    (ha : Ideal.Quotient.mk (Ideal.span {russell K}) a = θ (X i))
    (p : Fin 5 → K) (hp : eval p (russell K) = 0) (c : K)
    (hc : ∀ j, eval p (pderiv j a) = c * eval p (pderiv j (russell K))) : False := by
  obtain ⟨d, hA, hR⟩ := coord_tangent θ i a ha p hp
  have h : (1 : K) = c * 0 := by
    calc (1 : K) = ∑ j, eval p (pderiv j a) * d j := hA.symm
      _ = ∑ j, c * (eval p (pderiv j (russell K)) * d j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hc j, mul_assoc]
      _ = c * ∑ j, eval p (pderiv j (russell K)) * d j := (Finset.mul_sum _ _ _).symm
      _ = c * 0 := by rw [hR]
  rw [mul_zero] at h
  exact one_ne_zero h

/-- The same, stated with `IsCoord`: a polynomial with a critical point on `R = 0`
(`∇a(p) = c·∇R(p)`, `R(p) = 0`) is not a coordinate of `X × A¹`. -/
theorem not_isCoord_of_critical (a : MvPolynomial (Fin 5) K) (p : Fin 5 → K)
    (hp : eval p (russell K) = 0) (c : K)
    (hc : ∀ j, eval p (pderiv j a) = c * eval p (pderiv j (russell K))) :
    ¬ IsCoord a := by
  rintro ⟨θ, i, ha⟩
  exact coordinate_has_no_critical_point θ i a ha p hp c hc

/-- Five-equation form of `not_isCoord_of_critical` (one hypothesis per variable). -/
theorem not_isCoord_of_critical' (a : MvPolynomial (Fin 5) K) (p : Fin 5 → K)
    (hp : eval p (russell K) = 0) (c : K)
    (h0 : eval p (pderiv 0 a) = c * eval p (pderiv 0 (russell K)))
    (h1 : eval p (pderiv 1 a) = c * eval p (pderiv 1 (russell K)))
    (h2 : eval p (pderiv 2 a) = c * eval p (pderiv 2 (russell K)))
    (h3 : eval p (pderiv 3 a) = c * eval p (pderiv 3 (russell K)))
    (h4 : eval p (pderiv 4 a) = c * eval p (pderiv 4 (russell K))) :
    ¬ IsCoord a := by
  rintro ⟨θ, i, ha⟩
  obtain ⟨d, hA, hR⟩ := coord_tangent θ i a ha p hp
  rw [Fin.sum_univ_five] at hA hR
  have h : (1 : K) = 0 := by
    linear_combination -hA + c * hR + d 0 * h0 + d 1 * h1 + d 2 * h2 + d 3 * h3 + d 4 * h4
  exact one_ne_zero h

/-! ## Partial derivatives of `R` -/

theorem russell_eq_mul :
    russell K = X 0 + X 0 * X 0 * X 1 + X 2 * X 2 + X 3 * X 3 * X 3 := by
  rw [russell]
  ring

theorem eval_russell (p : Fin 5 → K) :
    eval p (russell K) = p 0 + p 0 ^ 2 * p 1 + p 2 ^ 2 + p 3 ^ 3 := by
  simp only [russell, map_add, map_mul, map_pow, eval_X]

/-- `∇R = (1 + 2xy, x², 2z, 3t², 0)`. -/
theorem eval_pderiv_russell (p : Fin 5 → K) :
    eval p (pderiv 0 (russell K)) = 1 + 2 * p 0 * p 1 ∧
    eval p (pderiv 1 (russell K)) = p 0 ^ 2 ∧
    eval p (pderiv 2 (russell K)) = 2 * p 2 ∧
    eval p (pderiv 3 (russell K)) = 3 * p 3 ^ 2 ∧
    eval p (pderiv 4 (russell K)) = 0 := by
  rw [russell_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := decide) only [map_add, map_mul, pderiv_mul, pderiv_X_self, pderiv_X_of_ne,
      map_one, map_zero, eval_X]; ring)

/-! ## The LINW family `a = l₀ + w·l₁` -/

/-- `linw l0 l1 = l0(x, y, z, t) + w · l1(x, y, z, t)` for linear forms with coefficient
vectors `l0, l1` (in the order `x, y, z, t`). -/
def linw (l0 l1 : Fin 4 → K) : MvPolynomial (Fin 5) K :=
  C (l0 0) * X 0 + C (l0 1) * X 1 + C (l0 2) * X 2 + C (l0 3) * X 3 +
    X 4 * (C (l1 0) * X 0 + C (l1 1) * X 1 + C (l1 2) * X 2 + C (l1 3) * X 3)

/-- `∇(l0 + w·l1) = (l0ₓ + w l1ₓ, l0_y + w l1_y, l0_z + w l1_z, l0_t + w l1_t, l1·(x,y,z,t))`. -/
theorem eval_pderiv_linw (l0 l1 : Fin 4 → K) (p : Fin 5 → K) :
    eval p (pderiv 0 (linw l0 l1)) = l0 0 + p 4 * l1 0 ∧
    eval p (pderiv 1 (linw l0 l1)) = l0 1 + p 4 * l1 1 ∧
    eval p (pderiv 2 (linw l0 l1)) = l0 2 + p 4 * l1 2 ∧
    eval p (pderiv 3 (linw l0 l1)) = l0 3 + p 4 * l1 3 ∧
    eval p (pderiv 4 (linw l0 l1)) = l1 0 * p 0 + l1 1 * p 1 + l1 2 * p 2 + l1 3 * p 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := decide) only [linw, map_add, map_mul, pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne, map_one, map_zero, eval_X, eval_C]; ring)

/-- **LINW corollary.** If scalars `x, y, z, t, w, c` satisfy
E0 `x + x²y + z² + t³ = 0`, E1 `l0ₓ + w l1ₓ = c(1 + 2xy)`, E2 `l0_y + w l1_y = c x²`,
E3 `l0_z + w l1_z = 2cz`, E4 `l0_t + w l1_t = 3ct²`, E5 `l1·(x, y, z, t) = 0`,
then `l0 + w·l1` is not a coordinate of `X × A¹`. Any field `K`. -/
theorem linw_not_isCoord (l0 l1 : Fin 4 → K) (x y z t w c : K)
    (E0 : x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0)
    (E1 : l0 0 + w * l1 0 = c * (1 + 2 * x * y))
    (E2 : l0 1 + w * l1 1 = c * x ^ 2)
    (E3 : l0 2 + w * l1 2 = c * (2 * z))
    (E4 : l0 3 + w * l1 3 = c * (3 * t ^ 2))
    (E5 : l1 0 * x + l1 1 * y + l1 2 * z + l1 3 * t = 0) :
    ¬ IsCoord (linw l0 l1) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := eval_pderiv_russell (K := K) ![x, y, z, t, w]
  obtain ⟨a0, a1, a2, a3, a4⟩ := eval_pderiv_linw l0 l1 ![x, y, z, t, w]
  refine not_isCoord_of_critical' (linw l0 l1) ![x, y, z, t, w] ?_ c ?_ ?_ ?_ ?_ ?_
  · rw [eval_russell]
    exact E0
  · rw [a0, r0]
    exact E1
  · rw [a1, r1]
    exact E2
  · rw [a2, r2]
    exact E3
  · rw [a3, r3]
    exact E4
  · rw [a4, r4, mul_zero]
    exact E5

/-- The scalar critical-point equations of `linw l0 l1` (E0–E5 of `linw_not_isCoord`). -/
def LinwCrit (l0 l1 : Fin 4 → K) : Prop :=
  ∃ x y z t w c : K, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
    l0 0 + w * l1 0 = c * (1 + 2 * x * y) ∧ l0 1 + w * l1 1 = c * x ^ 2 ∧
    l0 2 + w * l1 2 = c * (2 * z) ∧ l0 3 + w * l1 3 = c * (3 * t ^ 2) ∧
    l1 0 * x + l1 1 * y + l1 2 * z + l1 3 * t = 0

theorem LinwCrit.not_isCoord {l0 l1 : Fin 4 → K} (h : LinwCrit l0 l1) :
    ¬ IsCoord (linw l0 l1) := by
  obtain ⟨x, y, z, t, w, c, E0, E1, E2, E3, E4, E5⟩ := h
  exact linw_not_isCoord l0 l1 x y z t w c E0 E1 E2 E3 E4 E5

/-- **Origin family.** If `l0 + w₀·l1` has zero `y`-, `z`- and `t`-coefficients for some `w₀`,
then `(0, 0, 0, 0, w₀)` is a critical point (with `c = l0ₓ + w₀ l1ₓ`), so `l0 + w·l1` is not a
coordinate of `X × A¹`. Any field `K`. -/
theorem linw_origin_not_isCoord (l0 l1 : Fin 4 → K) (w0 : K)
    (h1 : l0 1 + w0 * l1 1 = 0) (h2 : l0 2 + w0 * l1 2 = 0) (h3 : l0 3 + w0 * l1 3 = 0) :
    ¬ IsCoord (linw l0 l1) :=
  linw_not_isCoord l0 l1 0 0 0 0 w0 (l0 0 + w0 * l1 0) (by ring) (by ring)
    (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
    (by ring)

/-! ## Transfer along the census symmetries

A certificate for one representative `(l0, l1)` gives `LinwCrit` for every function of its
orbit under `a ↦ κ·a`, `w ↦ ν w + μ` (`ν ≠ 0`) and `z ↦ −z`. In the census keying (`l1` up to
sign, `l0` modulo `l1` up to a nonzero factor, and `z ↦ −z`), every member `(l0', l1')` of the
class of `(l0, l1)` has `l0' = κ·l0 + μ·l1`, `l1' = ν·l1` with `ν = ±1`, possibly after `z ↦ −z`;
that is a property of the census code (classes.py), not proved in this file.
-/

/-- Affine transfer: if `l0' = κ·l0 + μ·l1` and `l1' = ν·l1` with `ν ≠ 0` (so that
`l0' + w·l1' = κ·l0 + (μ + ν w)·l1`), the critical point moves to
`(x, y, z, t, (κ w − μ)/ν)` with multiplier `κ c`. (`κ = 0` is allowed.) -/
theorem LinwCrit.of_affine {l0 l1 l0' l1' : Fin 4 → K} (κ μ ν : K) (hν : ν ≠ 0)
    (h0 : ∀ v, l0' v = κ * l0 v + μ * l1 v) (h1 : ∀ v, l1' v = ν * l1 v)
    (h : LinwCrit l0 l1) : LinwCrit l0' l1' := by
  obtain ⟨x, y, z, t, w, c, E0, E1, E2, E3, E4, E5⟩ := h
  have hw : (κ * w - μ) * ν⁻¹ * ν = κ * w - μ := by
    rw [mul_assoc, inv_mul_cancel₀ hν, mul_one]
  refine ⟨x, y, z, t, (κ * w - μ) * ν⁻¹, κ * c, E0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0 0, h1 0]; linear_combination κ * E1 + l1 0 * hw
  · rw [h0 1, h1 1]; linear_combination κ * E2 + l1 1 * hw
  · rw [h0 2, h1 2]; linear_combination κ * E3 + l1 2 * hw
  · rw [h0 3, h1 3]; linear_combination κ * E4 + l1 3 * hw
  · rw [h1 0, h1 1, h1 2, h1 3]; linear_combination ν * E5

/-- **One certificate covers its orbit.** If `LinwCrit l0 l1`, then for all `κ, μ` and `ν ≠ 0`,
`(κ·l0 + μ·l1) + w·(ν·l1)` is not a coordinate of `X × A¹`. -/
theorem LinwCrit.orbit_not_isCoord {l0 l1 : Fin 4 → K} (h : LinwCrit l0 l1) (κ μ ν : K)
    (hν : ν ≠ 0) :
    ¬ IsCoord (linw (fun v => κ * l0 v + μ * l1 v) (fun v => ν * l1 v)) :=
  (LinwCrit.of_affine (l0' := fun v => κ * l0 v + μ * l1 v) (l1' := fun v => ν * l1 v)
    κ μ ν hν (fun _ => rfl) (fun _ => rfl) h).not_isCoord

/-- `z ↦ −z` (it preserves `R`, which has `z` only in `z²`): negate the `z`-coefficients of `l0` and `l1`;
the new point is `(x, y, −z, t, w)`. -/
theorem LinwCrit.zflip {l0 l1 l0' l1' : Fin 4 → K}
    (h00 : l0' 0 = l0 0) (h01 : l0' 1 = l0 1) (h02 : l0' 2 = -l0 2) (h03 : l0' 3 = l0 3)
    (h10 : l1' 0 = l1 0) (h11 : l1' 1 = l1 1) (h12 : l1' 2 = -l1 2) (h13 : l1' 3 = l1 3)
    (h : LinwCrit l0 l1) : LinwCrit l0' l1' := by
  obtain ⟨x, y, z, t, w, c, E0, E1, E2, E3, E4, E5⟩ := h
  refine ⟨x, y, -z, t, w, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination E0
  · rw [h00, h10]; linear_combination E1
  · rw [h01, h11]; linear_combination E2
  · rw [h02, h12]; linear_combination -E3
  · rw [h03, h13]; linear_combination E4
  · rw [h10, h11, h12, h13]; linear_combination E5

end KorasRussell
