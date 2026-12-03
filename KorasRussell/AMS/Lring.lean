-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 2, file 3: B6, the ring L = K[x, x⁻¹][y].
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst

/-!
# The ring `L = K[x, x⁻¹][y]` with its lexicographic monomial order (blueprint B6)

`L K := AddMonoidAlgebra K (ℕ ×ₗ ℤ)`: the monomial `x^i y^j` is the exponent `mon j i = (j, i)`, and
the order on exponents is lexicographic, first by the `y`-degree `j`, then by the `x`-exponent `i`.
(The nested `Polynomial (LaurentPolynomial K)` was rejected: products, supports and coefficients of
powers are then two-level sums; here they are one `AddMonoidAlgebra.coeff_mul`.  Mathlib's
`supDegree` API needs an order bottom and strictly monotone addition, which exponents in `ℤ` do not
have, so the leading monomial `lm` is defined directly by `Finset.max'`.)

* `lm h`, `lc h`: leading monomial and leading coefficient; `lm_mul`, `lc_mul`
  (multiplicativity, `K` a field); `le_lm`, `lm_mem`.
* `MonicY D h`: `h` has `y`-degree `D` and `y^D` has coefficient exactly `1` (a monic polynomial in `y`).
* `evalL u v hu : L K →ₐ[K] E`, the evaluation `x ↦ u`, `y ↦ v` (`u ≠ 0`).
* `embL : K[x][y] →+* L K` and `IsPoly h` (no negative `x`-exponent).
-/

open Polynomial AddMonoidAlgebra

namespace AMS

/-- Exponents of monomials `x^i y^j`, as `(j, i)`, ordered lexicographically. -/
abbrev Mon : Type := ℕ ×ₗ ℤ

/-- The exponent of `x^i y^j`. -/
def mon (j : ℕ) (i : ℤ) : Mon := toLex (j, i)

/-- The `y`-degree of an exponent. -/
def yd (m : Mon) : ℕ := (ofLex m).1

/-- The `x`-exponent of an exponent. -/
def xe (m : Mon) : ℤ := (ofLex m).2

@[simp] theorem yd_mon (j : ℕ) (i : ℤ) : yd (mon j i) = j := rfl
@[simp] theorem xe_mon (j : ℕ) (i : ℤ) : xe (mon j i) = i := rfl
@[simp] theorem yd_add (a b : Mon) : yd (a + b) = yd a + yd b := rfl
@[simp] theorem xe_add (a b : Mon) : xe (a + b) = xe a + xe b := rfl
theorem mon_add (j k : ℕ) (i l : ℤ) : mon j i + mon k l = mon (j + k) (i + l) := rfl
theorem mon_zero : mon 0 0 = 0 := rfl

theorem mon_lt_iff (j k : ℕ) (i l : ℤ) : mon j i < mon k l ↔ j < k ∨ (j = k ∧ i < l) := by
  unfold mon
  rw [Prod.Lex.toLex_lt_toLex]

theorem lt_iff_mon (a b : Mon) : a < b ↔ yd a < yd b ∨ (yd a = yd b ∧ xe a < xe b) := by
  exact Prod.Lex.lt_iff

variable {K : Type*} [Field K]

/-- `L = K[x, x⁻¹][y]` as the monoid algebra of the exponents. -/
abbrev LR (K : Type*) [Field K] : Type _ := AddMonoidAlgebra K Mon

/-- The leading (largest) monomial of `h` in the lexicographic order (`0` for `h = 0`). -/
noncomputable def lm (h : LR K) : Mon :=
  if h0 : h.coeff.support.Nonempty then h.coeff.support.max' h0 else 0

/-- The leading coefficient of `h`. -/
noncomputable def lc (h : LR K) : K := h.coeff (lm h)

theorem support_nonempty_of_ne_zero {h : LR K} (h0 : h ≠ 0) : h.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h1
  exact h0 (AddMonoidAlgebra.coeff_eq_zero.mp h1)

theorem lm_mem {h : LR K} (h0 : h ≠ 0) : lm h ∈ h.coeff.support := by
  unfold lm
  rw [dif_pos (support_nonempty_of_ne_zero h0)]
  exact Finset.max'_mem _ _

theorem le_lm {h : LR K} {a : Mon} (ha : a ∈ h.coeff.support) : a ≤ lm h := by
  have hne : h.coeff.support.Nonempty := ⟨a, ha⟩
  unfold lm
  rw [dif_pos hne]
  exact Finset.le_max' _ _ ha

theorem lc_ne_zero {h : LR K} (h0 : h ≠ 0) : lc h ≠ 0 :=
  Finsupp.mem_support_iff.mp (lm_mem h0)

theorem coeff_eq_zero_of_lm_lt {h : LR K} {a : Mon} (ha : lm h < a) : h.coeff a = 0 := by
  by_contra hne
  exact absurd (le_lm (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr ha)

theorem lm_eq_of_mem {h : LR K} {a : Mon} (ha : a ∈ h.coeff.support)
    (hmax : ∀ b ∈ h.coeff.support, b ≤ a) : lm h = a :=
  le_antisymm (hmax _ (lm_mem (fun h0 => by rw [h0] at ha; simp at ha))) (le_lm ha)

theorem lm_single (m : Mon) {c : K} (hc : c ≠ 0) : lm (single m c) = m := by
  apply lm_eq_of_mem
  · simp [hc]
  · intro b hb
    have : b = m := by
      by_contra hne
      have : (single m c).coeff b = 0 := by simp [hne, Finsupp.single_apply, Ne.symm hne]
      exact (Finsupp.mem_support_iff.mp hb) this
    exact this.le

theorem lc_single (m : Mon) {c : K} (hc : c ≠ 0) : lc (single m c) = c := by
  unfold lc
  rw [lm_single m hc]
  simp

theorem lm_one : lm (1 : LR K) = 0 := by
  rw [AddMonoidAlgebra.one_def, lm_single _ one_ne_zero]

theorem lc_one : lc (1 : LR K) = 1 := by
  rw [AddMonoidAlgebra.one_def, lc_single _ one_ne_zero]

/-- The top monomials of `p` and `q` are the only pair of support monomials with this sum. -/
theorem eq_of_add_eq_lm {p q : LR K} {a b : Mon} (ha : a ∈ p.coeff.support)
    (hb : b ∈ q.coeff.support) (h : a + b = lm p + lm q) : a = lm p ∧ b = lm q := by
  have h1 := le_lm ha
  have h2 := le_lm hb
  refine ⟨?_, ?_⟩
  · by_contra hne
    have : a < lm p := lt_of_le_of_ne h1 hne
    have := add_lt_add_of_lt_of_le this h2
    rw [h] at this
    exact lt_irrefl _ this
  · by_contra hne
    have : b < lm q := lt_of_le_of_ne h2 hne
    have := add_lt_add_of_le_of_lt h1 this
    rw [h] at this
    exact lt_irrefl _ this

theorem coeff_mul_lm_add {p q : LR K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (lm p + lm q) = lc p * lc q := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single (lm p)]
  · dsimp only
    rw [Finset.sum_eq_single (lm q)]
    · simp [lc]
    · intro b hb hne
      rw [if_neg]
      intro h
      exact hne (eq_of_add_eq_lm (lm_mem hp) hb h).2
    · intro h
      exact absurd (lm_mem hq) h
  · intro b hb hne
    dsimp only
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro h
    exact hne (eq_of_add_eq_lm hb hc h).1
  · intro h
    exact absurd (lm_mem hp) h

theorem exists_add_of_mem_support_mul {p q : LR K} {a : Mon} (ha : a ∈ (p * q).coeff.support) :
    ∃ x ∈ p.coeff.support, ∃ y ∈ q.coeff.support, x + y = a := by
  classical
  have h := Finsupp.mem_support_iff.mp ha
  rw [AddMonoidAlgebra.coeff_mul] at h
  unfold Finsupp.sum at h
  obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, hy, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨x, hx, y, hy, ?_⟩
  by_contra hne
  exact h2 (by dsimp only; rw [if_neg hne])

theorem lm_mul {p q : LR K} (hp : p ≠ 0) (hq : q ≠ 0) : lm (p * q) = lm p + lm q := by
  have hne : (p * q).coeff (lm p + lm q) ≠ 0 := by
    rw [coeff_mul_lm_add hp hq]
    exact mul_ne_zero (lc_ne_zero hp) (lc_ne_zero hq)
  apply lm_eq_of_mem (Finsupp.mem_support_iff.mpr hne)
  intro b hb
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_add_of_mem_support_mul hb
  exact add_le_add (le_lm hx) (le_lm hy)

theorem lc_mul {p q : LR K} (hp : p ≠ 0) (hq : q ≠ 0) : lc (p * q) = lc p * lc q := by
  unfold lc
  rw [lm_mul hp hq]
  exact coeff_mul_lm_add hp hq

theorem mul_ne_zero_LR {p q : LR K} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h
  have := lc_mul hp hq
  rw [h] at this
  have h0 : lc (0 : LR K) = 0 := by simp [lc]
  rw [h0] at this
  exact mul_ne_zero (lc_ne_zero hp) (lc_ne_zero hq) this.symm

/-! ### Evaluation `x ↦ u`, `y ↦ v` -/

section Eval

variable {E : Type*} [Field E] [Algebra K E]

/-- The monoid homomorphism `x^i y^j ↦ v^j u^i`, for `u ≠ 0`. -/
noncomputable def monoHom (u v : E) (hu : u ≠ 0) : Multiplicative Mon →* E where
  toFun a := v ^ yd (Multiplicative.toAdd a) * u ^ xe (Multiplicative.toAdd a)
  map_one' := by
    show v ^ (0 : ℕ) * u ^ (0 : ℤ) = 1
    simp
  map_mul' a b := by
    show v ^ (yd (Multiplicative.toAdd a) + yd (Multiplicative.toAdd b)) *
      u ^ (xe (Multiplicative.toAdd a) + xe (Multiplicative.toAdd b)) = _
    rw [pow_add, zpow_add₀ hu]
    ring

/-- The evaluation `ε : L → E`, `x ↦ u`, `y ↦ v`. -/
noncomputable def evalL (u v : E) (hu : u ≠ 0) : LR K →ₐ[K] E :=
  AddMonoidAlgebra.lift K E Mon (monoHom u v hu)

theorem evalL_single (u v : E) (hu : u ≠ 0) (m : Mon) (c : K) :
    evalL (K := K) u v hu (single m c) = algebraMap K E c * (v ^ yd m * u ^ xe m) := by
  rw [evalL, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

theorem evalL_x (u v : E) (hu : u ≠ 0) : evalL (K := K) u v hu (single (mon 0 1) 1) = u := by
  rw [evalL_single]
  simp

theorem evalL_y (u v : E) (hu : u ≠ 0) : evalL (K := K) u v hu (single (mon 1 0) 1) = v := by
  rw [evalL_single]
  simp

end Eval

/-! ### `K[x][y] ⊆ L` -/

/-- `K[x] ⊆ L`, `x ↦ x`. -/
noncomputable def embX : K[X] →+* LR K :=
  (Polynomial.aeval (single (mon 0 1) (1 : K) : LR K)).toRingHom

/-- `K[x][y] ⊆ L`: `y ↦ y`, coefficients through `embX`. -/
noncomputable def embL : K[X][X] →+* LR K :=
  Polynomial.eval₂RingHom embX (single (mon 1 0) (1 : K))

theorem embX_monomial (i : ℕ) (c : K) : embX (monomial i c) = single (mon 0 i) c := by
  have h1 : (single (mon 0 (i : ℤ)) (1 : K) : LR K) = single (mon 0 1) 1 ^ i := by
    rw [AddMonoidAlgebra.single_pow]
    congr 1
    · show mon 0 (i : ℤ) = i • mon 0 1
      induction i with
      | zero => rfl
      | succ n ih => rw [succ_nsmul, ← ih, mon_add]; simp
    · simp
  show Polynomial.aeval (single (mon 0 1) (1 : K) : LR K) (monomial i c) = _
  rw [aeval_monomial, ← h1, AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

theorem single_y_pow (j : ℕ) : (single (mon 1 0) (1 : K) : LR K) ^ j = single (mon j 0) 1 := by
  rw [AddMonoidAlgebra.single_pow]
  congr 1
  · show j • mon 1 0 = mon j 0
    induction j with
    | zero => rfl
    | succ n ih => rw [succ_nsmul, ih, mon_add]; simp
  · simp

theorem embL_monomial (j i : ℕ) (c : K) :
    embL (monomial j (monomial i c)) = single (mon j i) c := by
  show eval₂ embX (single (mon 1 0) (1 : K)) (monomial j (monomial i c)) = _
  rw [eval₂_monomial, embX_monomial, single_y_pow, AddMonoidAlgebra.single_mul_single]
  simp [mon_add]

section Eval2

variable {E : Type*} [Field E] [Algebra K E]

/-- `ε (H(x, y)) = H(u, v)` for `H ∈ K[x][y]`. -/
theorem evalL_embL (u v : E) (hu : u ≠ 0) (H : K[X][X]) :
    evalL (K := K) u v hu (embL H) = H.eval₂ (Polynomial.aeval u).toRingHom v := by
  have h := Polynomial.hom_eval₂ H embX (evalL (K := K) u v hu).toRingHom
    (single (mon 1 0) (1 : K))
  show (evalL (K := K) u v hu).toRingHom (eval₂ embX (single (mon 1 0) (1 : K)) H) = _
  rw [h]
  have hy : (evalL (K := K) u v hu).toRingHom (single (mon 1 0) (1 : K)) = v := evalL_y u v hu
  rw [hy]
  congr 1
  refine RingHom.ext fun p => ?_
  show evalL (K := K) u v hu (Polynomial.aeval (single (mon 0 1) (1 : K) : LR K) p) = _
  rw [← Polynomial.aeval_algHom_apply, evalL_x]
  rfl

end Eval2

/-- `ε (H(x, y)) = H(f(z), g(z))` in `K(z)`, as the body of `evalFG` (blueprint B5). -/
theorem evalL_embL_compRF (f g : K[X]) (hf : f ≠ 0) (H : K[X][X]) :
    evalL (K := K) (algebraMap K[X] (RatFunc K) f) (algebraMap K[X] (RatFunc K) g)
        (RatFunc.algebraMap_ne_zero hf) (embL H) =
      H.eval₂ (compRF f).toRingHom (algebraMap K[X] (RatFunc K) g) := by
  rw [evalL_embL]
  congr 1
  refine RingHom.ext fun p => ?_
  show Polynomial.aeval (algebraMap K[X] (RatFunc K) f) p = compRF f p
  rw [compRF_apply, aeval_algebraMap_rf]

/-! ### `K[x][y]`, monic polynomials in `y` -/

/-- No negative `x`-exponent: `h ∈ K[x][y]`. -/
def IsPoly (h : LR K) : Prop := ∀ m ∈ h.coeff.support, 0 ≤ xe m

/-- `h` is a monic polynomial in `y` of degree `D` (over `K[x, x⁻¹]`): every monomial has `y`-degree
at most `D`, and the `y^D`-part of `h` is exactly `y^D`. -/
def MonicY (D : ℕ) (h : LR K) : Prop :=
  (∀ m ∈ h.coeff.support, yd m ≤ D) ∧ ∀ i : ℤ, h.coeff (mon D i) = if i = 0 then 1 else 0

theorem MonicY.coeff_top {D : ℕ} {h : LR K} (hh : MonicY D h) : h.coeff (mon D 0) = 1 := by
  rw [hh.2 0, if_pos rfl]

theorem MonicY.ne_zero {D : ℕ} {h : LR K} (hh : MonicY D h) : h ≠ 0 := by
  intro h0
  have := hh.coeff_top
  rw [h0] at this
  simp at this

theorem eq_mon_of_yd {D : ℕ} {a : Mon} (h : yd a = D) : a = mon D (xe a) := by
  show a = toLex (D, xe a)
  rw [← h]
  rfl

theorem MonicY.lm_eq {D : ℕ} {h : LR K} (hh : MonicY D h) : lm h = mon D 0 := by
  have hmem : mon D 0 ∈ h.coeff.support := by
    rw [Finsupp.mem_support_iff, hh.coeff_top]
    exact one_ne_zero
  apply lm_eq_of_mem hmem
  intro b hb
  have hy := hh.1 b hb
  rcases hy.lt_or_eq with hlt | heq
  · exact ((lt_iff_mon b (mon D 0)).mpr (Or.inl hlt)).le
  · have hb' : b = mon D (xe b) := eq_mon_of_yd heq
    have hco := hh.2 (xe b)
    rw [← hb'] at hco
    have hne := Finsupp.mem_support_iff.mp hb
    have hx : xe b = 0 := by
      by_contra hx
      rw [if_neg hx] at hco
      exact hne hco
    rw [hb', hx]

theorem MonicY.lc_eq {D : ℕ} {h : LR K} (hh : MonicY D h) : lc h = 1 := by
  unfold lc
  rw [hh.lm_eq]
  exact hh.coeff_top

theorem monicY_one : MonicY (K := K) 0 1 := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [AddMonoidAlgebra.one_def] at hm
    have : m = 0 := by
      by_contra hne
      have : (single (0 : Mon) (1 : K)).coeff m = 0 := by simp [hne]
      exact (Finsupp.mem_support_iff.mp hm) this
    rw [this]
    rfl
  · intro i
    rw [AddMonoidAlgebra.one_def]
    by_cases hi : i = 0
    · subst hi
      simp [mon_zero]
    · have : mon 0 i ≠ 0 := by
        intro h
        apply hi
        have := congrArg xe h
        exact this
      simp [hi, this]

theorem MonicY.mul {D E : ℕ} {p q : LR K} (hp : MonicY D p) (hq : MonicY E q) :
    MonicY (D + E) (p * q) := by
  classical
  have hmp : mon D 0 ∈ p.coeff.support := by
    rw [Finsupp.mem_support_iff, hp.coeff_top]
    exact one_ne_zero
  have hmq : mon E 0 ∈ q.coeff.support := by
    rw [Finsupp.mem_support_iff, hq.coeff_top]
    exact one_ne_zero
  have key : ∀ a ∈ p.coeff.support, ∀ b ∈ q.coeff.support, yd (a + b) = D + E →
      a = mon D 0 ∧ b = mon E 0 := by
    intro a ha b hb h
    have h1 := hp.1 a ha
    have h2 := hq.1 b hb
    rw [yd_add] at h
    have ha' : yd a = D := by omega
    have hb' : yd b = E := by omega
    have hco1 := hp.2 (xe a)
    have hco2 := hq.2 (xe b)
    rw [← eq_mon_of_yd ha'] at hco1
    rw [← eq_mon_of_yd hb'] at hco2
    have n1 := Finsupp.mem_support_iff.mp ha
    have n2 := Finsupp.mem_support_iff.mp hb
    have x1 : xe a = 0 := by
      by_contra hx
      rw [if_neg hx] at hco1
      exact n1 hco1
    have x2 : xe b = 0 := by
      by_contra hx
      rw [if_neg hx] at hco2
      exact n2 hco2
    constructor
    · rw [eq_mon_of_yd ha', x1]
    · rw [eq_mon_of_yd hb', x2]
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul hm
    rw [yd_add]
    exact add_le_add (hp.1 a ha) (hq.1 b hb)
  · intro i
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    rw [Finset.sum_eq_single (mon D 0)]
    · dsimp only
      rw [Finset.sum_eq_single (mon E 0)]
      · rw [hp.coeff_top, hq.coeff_top]
        by_cases hi : i = 0
        · subst hi
          simp [mon_add]
        · rw [if_neg hi, if_neg]
          intro h
          apply hi
          have := congrArg xe h
          simpa [mon_add] using this.symm
      · intro b hb hne
        rw [if_neg]
        intro h
        have h' : yd (mon D 0 + b) = D + E := by rw [h]; rfl
        exact hne (key _ hmp b hb h').2
      · intro h
        exact absurd hmq h
    · intro b hb hne
      dsimp only
      apply Finset.sum_eq_zero
      intro c hc
      rw [if_neg]
      intro h
      have h' : yd (b + c) = D + E := by rw [h]; rfl
      exact hne (key b hb c hc h').1
    · intro h
      exact absurd hmp h

theorem isPoly_add {p q : LR K} (hp : IsPoly p) (hq : IsPoly q) : IsPoly (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem isPoly_single (m : Mon) (c : K) (hm : 0 ≤ xe m) : IsPoly (single m c) := by
  intro a ha
  have := Finsupp.support_single_subset ha
  rw [Finset.mem_singleton] at this
  rw [this]
  exact hm

/-- Elements of `K[x][y]` have no negative `x`-exponent. -/
theorem isPoly_embL (H : K[X][X]) : IsPoly (embL H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact isPoly_add hp hq
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add]
      exact isPoly_add ha hb
    | monomial i c =>
      rw [embL_monomial]
      exact isPoly_single _ _ (by simp)

/-- Conversely, an element of `L` without negative `x`-exponent comes from `K[x][y]`. -/
theorem exists_embL_of_isPoly {h : LR K} (hh : IsPoly h) : ∃ H : K[X][X], embL H = h := by
  classical
  refine ⟨∑ m ∈ h.coeff.support, monomial (yd m) (monomial (xe m).toNat (h.coeff m)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single h]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [embL_monomial]
  congr 1
  have := Int.toNat_of_nonneg (hh m hm)
  rw [this]
  exact (eq_mon_of_yd rfl).symm

end AMS
