import Mathlib

/-!
# Algebraic identities behind the Koras-Russell cubic attempts (D3, D4)

R = x + x^2 y + z^2 + t^3.  Only the algebraic identities are formalised; the topology
(Borel-Moore homology, Kaliman's theorem, pi_1) is not.  Denominators are kept in the
statements wherever that is the honest form (the field `K` has them); the proofs clear them.

Supports the identities computation #mx6xqlxg-yhlr13 (checked there in sympy).
Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Not built locally.
-/

/-- The Russell cubic `R = x + x^2 y + z^2 + t^3`. -/
def kr {K : Type*} [CommRing K] (x y z t : K) : K := x + x^2*y + z^2 + t^3

/-- Division lemma used to avoid version-dependent names: `(a / b) * b = a` for `b ≠ 0`. -/
theorem kr_aux_div {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) : a / b * b = a := by
  first
    | (rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one])
    | (field_simp)

/-! ## 1. C*-scaling (D2 part 5) -/

theorem kr_scaling {K : Type*} [Field K] (l x y z t : K) (hl : l ≠ 0) :
    kr (l^6*x) (l⁻¹^6*y) (l^3*z) (l^2*t) = l^6 * kr x y z t := by
  have h : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  have h6 : (l * l⁻¹)^6 = 1 := by rw [h, one_pow]
  unfold kr
  linear_combination (l^6*x^2*y) * h6

/-! ## 2. The S2 normalisation: lambda = gamma/beta, mu = 1/(gamma lambda^2), c = beta^8/gamma^9 -/

theorem kr_S2_scaled {K : Type*} [Field K] (β γ w y z t : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    (1 / (γ * (γ/β)^2)) *
        (β * ((γ/β)^3 * z) + γ * ((γ/β)^2 * t) + w * y * ((γ/β)^6)⁻¹)
      = z + t + (β^8/γ^9) * w * y := by
  first
    | (field_simp; done)
    | (field_simp; ring1)

/-! ## 3. The fibre cubic on {x = e} when beta ≠ 0 (D2 part 3) -/

/-- p = -delta e^2 / beta. -/
def kr_p {K : Type*} [Field K] (β δ e : K) : K := -δ*e^2/β

/-- k0 = e - alpha e^3/beta - gamma^2 e^4/(4 beta^2). -/
def kr_k0 {K : Type*} [Field K] (α β γ e : K) : K := e - α*e^3/β - γ^2*e^4/(4*β^2)

/-- Cleared form: if `β y = -(α e + γ z + δ t)` then `β R(e,y,z,t) = β z^2 - γ e^2 z + β t^3 - δ e^2 t + β e - α e^3`. -/
theorem kr_cubic_y_cleared {K : Type*} [CommRing K] (α β γ δ e y z t : K)
    (hy : β * y = -(α*e + γ*z + δ*t)) :
    β * kr e y z t = β*z^2 - γ*e^2*z + β*t^3 - δ*e^2*t + β*e - α*e^3 := by
  unfold kr
  linear_combination e^2 * hy

theorem kr_cubic_y {K : Type*} [Field K] [CharZero K] (α β γ δ e z t : K) (hβ : β ≠ 0) :
    β * kr e (-(α*e + γ*z + δ*t)/β) z t
      = β * ((z - γ*e^2/(2*β))^2 + t^3 + kr_p β δ e * t + kr_k0 α β γ e) := by
  unfold kr kr_p kr_k0
  first
    | ring1
    | (field_simp; done)
    | (field_simp; ring1)

/-! ## 4. The discriminant of the t-cubic -/

/-- B(e) = N(e) / (16 beta^4) with N the explicit polynomial below. -/
def kr_B {K : Type*} [Field K] (α β γ δ e : K) : K :=
  (432*α^2*β^2*e^4 - 864*α*β^3*e^2 + 216*α*β*γ^2*e^5 + 432*β^4 - 216*β^2*γ^2*e^3
    - 64*β*δ^3*e^4 + 27*γ^4*e^6) / (16*β^4)

theorem kr_disc {K : Type*} [Field K] [CharZero K] (α β γ δ e : K) (hβ : β ≠ 0) :
    4 * (kr_p β δ e)^3 + 27 * (kr_k0 α β γ e)^2 = e^2 * kr_B α β γ δ e := by
  unfold kr_p kr_k0 kr_B
  first
    | (field_simp; done)
    | (field_simp; ring1)
    | (have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
       linear_combination (-27 * α^2 * β⁻¹^3 * β * e^6 - 27 * α^2 * β⁻¹^2 * e^6 + 54 * α * β⁻¹^3 * β^2 * e^4 - 27 * α * β⁻¹^3 * e^7 * γ^2/2 + 54 * α * β⁻¹^2 * β * e^4 + 54 * α * β⁻¹ * e^4 - 27 * β⁻¹^3 * β^3 * e^2 + 27 * β⁻¹^3 * β * e^5 * γ^2/2 + 4 * β⁻¹^3 * δ^3 * e^6 - 27 * β⁻¹^2 * β^2 * e^2 + 27 * β⁻¹^2 * e^5 * γ^2/2 - 27 * β⁻¹ * β * e^2 - 27 * e^2) * hb)

theorem kr_B_zero {K : Type*} [Field K] [CharZero K] (α β γ δ : K) (hβ : β ≠ 0) :
    kr_B α β γ δ 0 = 27 := by
  unfold kr_B
  have h16 : (16*β^4 : K) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hβ)
  rw [div_eq_iff h16]
  ring

/-- 16 beta^4 B(e) is the displayed polynomial N(e) (so the coefficients below are those of B up to the unit 16 beta^4). -/
theorem kr_B_expand {K : Type*} [Field K] [CharZero K] (α β γ δ e : K) (hβ : β ≠ 0) :
    kr_B α β γ δ e * (16*β^4)
      = 432*β^4 + 0*e - 864*α*β^3*e^2 - 216*β^2*γ^2*e^3 + (432*α^2*β^2 - 64*β*δ^3)*e^4
          + 216*α*β*γ^2*e^5 + 27*γ^4*e^6 := by
  have h16 : (16*β^4 : K) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hβ)
  have h := kr_aux_div (432*α^2*β^2*e^4 - 864*α*β^3*e^2 + 216*α*β*γ^2*e^5 + 432*β^4
    - 216*β^2*γ^2*e^3 - 64*β*δ^3*e^4 + 27*γ^4*e^6) (16*β^4) h16
  unfold kr_B
  linear_combination h

/-! ## 5. B constant forces alpha = gamma = delta = 0 -/

theorem kr_B_const {K : Type*} [Field K] [CharZero K] (α β γ δ : K) (hβ : β ≠ 0)
    (h2 : -864*α*β^3 = 0)
    (h3 : -216*β^2*γ^2 = 0)
    (h4 : 432*α^2*β^2 - 64*β*δ^3 = 0)
    (h5 : 216*α*β*γ^2 = 0)
    (h6 : 27*γ^4 = 0) :
    α = 0 ∧ γ = 0 ∧ δ = 0 := by
  have h864 : (864 : K) ≠ 0 := by norm_num
  have h27 : (27 : K) ≠ 0 := by norm_num
  have h64 : (64 : K) ≠ 0 := by norm_num
  have hb3 : β^3 ≠ 0 := pow_ne_zero 3 hβ
  have hα : α = 0 := by
    have h : (864*β^3) * α = 0 := by linear_combination (-1 : K) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h864 hb3)
  have hγ : γ = 0 := by
    have h : γ^4 = 0 := (mul_eq_zero.mp h6).resolve_left h27
    by_contra hne
    exact pow_ne_zero 4 hne h
  have hδ : δ = 0 := by
    have h : (64*β) * δ^3 = 0 := by
      linear_combination (-1 : K) * h4 + 432*β^2*α * hα
    have h' : δ^3 = 0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h64 hβ)
    by_contra hne
    exact pow_ne_zero 3 hne h'
  exact ⟨hα, hγ, hδ⟩

/-! ## 6. Two lines when beta = 0, gamma delta ≠ 0 (D2 part 4) -/

/-- The t-derivative of R(x, y, -(alpha x + delta t)/gamma, t), by the chain rule:
    dR/dt + dR/dz * dz/dt = 3 t^2 + 2 z (-delta/gamma) with z = -(alpha x + delta t)/gamma. -/
def kr_dT {K : Type*} [Field K] (α γ δ x t : K) : K :=
  3*t^2 + 2*(-(α*x + δ*t)/γ)*(-δ/γ)

theorem kr_two_lines {K : Type*} [Field K] (α γ δ y : K) (t : K) (hγ : γ ≠ 0) :
    kr 0 y (-(δ*t)/γ) t = t^2 * (t + δ^2/γ^2) ∧
    kr_dT α γ δ 0 (-δ^2/γ^2) = δ^4/γ^4 := by
  constructor
  · unfold kr
    ring
  · unfold kr_dT
    ring

/-! ## 7. Meridian expansions (D2 part 2) -/

/-- t = -alpha x/delta substituted: x + x^2 y + z^2 - alpha^3 x^3/delta^3. -/
def kr_eqT {K : Type*} [Field K] (α δ x y z : K) : K := x + x^2*y + z^2 - α^3*x^3/δ^3

/-- With X(z) = -z^2 + c4 z^4, c4 = -y: eqT(X(z), z) = z^6 * (...). -/
theorem kr_meridian_t {K : Type*} [Field K] (α δ y z : K) :
    kr_eqT α δ (-z^2 + (-y)*z^4) y z =
      z^6 * (2*y^2 + α^3/δ^3 + (y^3 + 3*(α^3/δ^3)*y)*z^2 + 3*(α^3/δ^3)*y^2*z^4
              + (α^3/δ^3)*y^3*z^6) := by
  unfold kr_eqT
  ring

/-- z = -alpha x/gamma substituted: x + x^2 (y + alpha^2/gamma^2) + t^3. -/
def kr_eqZ {K : Type*} [Field K] (α γ x y t : K) : K := x + x^2*(y + α^2/γ^2) + t^3

/-- With X(t) = -t^3 + c6 t^6, c6 = -(y + alpha^2/gamma^2): eqZ(X(t), t) = t^9 * (...). -/
theorem kr_meridian_z {K : Type*} [Field K] (α γ y t : K) :
    kr_eqZ α γ (-t^3 + (-(y + α^2/γ^2))*t^6) y t =
      t^9 * (2*(y + α^2/γ^2)^2 + (y + α^2/γ^2)^3*t^3) := by
  unfold kr_eqZ
  ring

/-! ## 8. The x-family: the fibre x = e is a graph over (z, t) -/

/-- The sample function f of D2 part (1). -/
def kr_f {K : Type*} [CommRing K] (x y z t : K) : K :=
  3*y^2*z + x*t - 2*y*t^2 + z^3 + 5*x^2*y

theorem kr_xfamily_graph {K : Type*} [Field K] (k : ℕ) (e c y z t w : K) (he : e ≠ 0)
    (hy : y = -(e + z^2 + t^3)/e^2)
    (hw : w = (c - kr_f e y z t)/e^k) :
    kr e y z t = 0 ∧ kr_f e y z t + w*e^k - c = 0 := by
  have h2 := kr_aux_div (-(e + z^2 + t^3)) (e^2) (pow_ne_zero 2 he)
  have hk := kr_aux_div (c - kr_f e y z t) (e^k) (pow_ne_zero k he)
  constructor
  · unfold kr
    linear_combination e^2 * hy + h2
  · linear_combination e^k * hw + hk

/-! ## 9. Genus-one fibres (D2 part 6) -/

def kr_G {K : Type*} [CommRing K] (α β γ c z t : K) : K := -α*(z^2 + t^3) + β*z + γ*t - c

/-- Homogenisation W^3 G(Z/W, T/W), written out. -/
def kr_Gh {K : Type*} [CommRing K] (α β γ c Z T W : K) : K :=
  -α*(Z^2*W + T^3) + β*Z*W^2 + γ*T*W^2 - c*W^3

/-- The partial derivative dGh/dW, written out. -/
def kr_dGh {K : Type*} [CommRing K] (α β γ c Z T W : K) : K :=
  -α*Z^2 + 2*β*Z*W + 2*γ*T*W - 3*c*W^2

theorem kr_cubic_genus_one {K : Type*} [Field K] (α β γ c : K) (hα : α ≠ 0) :
    (∀ Z T W : K, W ≠ 0 → kr_Gh α β γ c Z T W = W^3 * kr_G α β γ c (Z/W) (T/W)) ∧
    (∀ Z T : K, kr_Gh α β γ c Z T 0 = -α*T^3) ∧
    kr_Gh α β γ c 1 0 0 = 0 ∧
    kr_dGh α β γ c 1 0 0 = -α ∧
    kr_dGh α β γ c 1 0 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z T W hW
    have h : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
    unfold kr_Gh kr_G
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | linear_combination (T^3 * W^2 * α * W⁻¹^2 + T^3 * W * α * W⁻¹ + T^3 * α - T * W^2 * γ + W^2 * Z^2 * α * W⁻¹ - W^2 * Z * β + W * Z^2 * α) * h
  · intro Z T
    unfold kr_Gh
    ring
  · unfold kr_Gh
    ring
  · unfold kr_dGh
    ring
  · have h : kr_dGh α β γ c 1 0 0 = -α := by
      unfold kr_dGh
      ring
    rw [h]
    exact neg_ne_zero.mpr hα
