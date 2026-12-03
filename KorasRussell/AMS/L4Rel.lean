-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, Opus file 2: Lemma 4, the degree bound (B-ii).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps
import KorasRussell.AMS.Lem4

/-!
# Makar-Limanov's Lemma 4, case (B): the minimal relation has `y`-degree `≤ D_{s+1}` (PROOF_L4_L6.md, 2.8 (B-ii))

If `ε(g_s)^{a_s} = ∑_t σ(β_t) b_t` with `β_t ∈ K(x)`, clear denominators (`δ β_t = γ_t ∈ K[x]`), form
`H' = δ(x) g_s^{a_s} - ∑_t γ_t(x) P_s(t)` in `L`, multiply by `x^M` to land in `K[x][y]`, and use that the
minimal relation `Q` divides every relation. `H'` has `y`-degree `D_{s+1}` with nonzero `y^{D_{s+1}}`-part `δ(x)`.

* `coeff_embX`, `coeff_embX_mul_top`, `eps_embX`: `K[x] ⊆ L` and `ε` on it.
* `natDegree_relation_le` (statement of AMS_Plan2, namespace `AMS`).
-/

open Polynomial AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

theorem embX_eq_embL_C (p : K[X]) : (embX p : LR K) = embL (C p) := by
  show embX p = eval₂ embX (single (mon 1 0) (1 : K)) (C p)
  rw [eval₂_C]

/-- Coefficients of `p(x) ∈ L`. -/
theorem coeff_embX (p : K[X]) (j : ℕ) (i : ℤ) :
    (embX p : LR K).coeff (mon j i) = if j = 0 ∧ 0 ≤ i then p.coeff i.toNat else 0 := by
  rw [embX_eq_embL_C, coeff_embL, Polynomial.coeff_C]
  by_cases hj : j = 0 <;> by_cases hi : 0 ≤ i <;> simp [hj, hi]

theorem yd_of_mem_embX {p : K[X]} {w : Mon} (hw : w ∈ (embX p : LR K).coeff.support) : yd w = 0 := by
  have hne := Finsupp.mem_support_iff.mp hw
  rw [eq_mon_of_yd (rfl : yd w = yd w), coeff_embX] at hne
  by_contra h
  exact hne (by rw [ite_eq_right (fun h' => h h'.1)])

theorem yd_le_of_mem_embX_mul {p : K[X]} {q : LR K} {D : ℕ} (hq : ∀ v ∈ q.coeff.support, yd v ≤ D)
    {w : Mon} (hw : w ∈ (embX p * q).coeff.support) : yd w ≤ D := by
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
  rw [yd_add, yd_of_mem_embX hu, zero_add]
  exact hq v hv

/-- The `y^D`-part of `p(x) · q`, for `q` monic in `y` of degree `D`, is `p(x) y^D`. -/
theorem coeff_embX_mul_top {p : K[X]} {q : LR K} {D : ℕ} (hq : MonicY D q) (i : ℤ) :
    (embX p * q).coeff (mon D i) = (embX p : LR K).coeff (mon 0 i) := by
  classical
  rw [coeff_mul_of_pairs (h₁ := embX p) (h₂ := q) {(mon 0 i, mon D 0)}]
  · rw [Finset.sum_singleton, hq.coeff_top, mul_one]
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    show mon 0 i + mon D 0 = mon D i
    rw [mon_add]
    simp
  · intro u hu v hv huv
    rw [Finset.mem_singleton]
    have hyu := yd_of_mem_embX hu
    have hy := congrArg yd huv
    have hx := congrArg xe huv
    simp only [yd_add, xe_add, yd_mon, xe_mon] at hy hx
    obtain ⟨_, h2⟩ := monicY_top_of_mem hq hv
    have hyv : yd v = D := by omega
    have hxv := h2 hyv
    have hu' : u = mon 0 i := mon_ext_yx (by rw [hyu, yd_mon]) (by rw [xe_mon]; omega)
    have hv' : v = mon D 0 := mon_ext_yx (by rw [hyv, yd_mon]) (by rw [xe_mon, hxv])
    rw [hu', hv']

/-- `ε(p(x)) = σ(p) = p(f)`. -/
theorem eps_embX (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) (p : K[X]) :
    eps f g hf (embX p) = substF f hn (algebraMap K[X] (RatFunc K) p) := by
  rw [embX_eq_embL_C]
  have h := evalL_embL_compRF f g hf (C p)
  unfold eps
  rw [h, eval₂_C, substF_algebraMap]
  exact compRF_apply f p

section Rel

variable (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)

/-- 2.8 (B-ii): if `A_1 = 0` (i.e. `ε(g_s)^{a_s}` lies in the `K(f)`-span of the `b_t`), a polynomial `Q`
dividing every relation has `y`-degree `≤ D_{s+1}` (clear denominators, then `Q ∣ H`). -/
theorem natDegree_relation_le (Q : K[X][X])
    (hdvd : ∀ H : K[X][X], eps f g hf (embL H) = 0 → Q ∣ H) (β : ℕ → RatFunc K)
    (hβ : eps f g hf (S.G s) ^ S.a s =
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β t) * S.b t) :
    Q.natDegree ≤ Dr S.a (s + 1) := by
  classical
  set D := Dr S.a (s + 1) with hD
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  have hmon := S.monicY_G hn
  have hGa : MonicY D (S.G s ^ S.a s) := by
    rw [hD, Dr_succ]
    exact monicY_pow (hmon s le_rfl) _
  -- clear denominators: `δ β_t = γ_t ∈ K[x]`
  obtain ⟨b, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X])
    (Finset.range D) β
  set δ : K[X] := (b : K[X]) with hδdef
  have hδ0 : δ ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hγex : ∀ t, ∃ γ : K[X], t ∈ Finset.range D →
      algebraMap K[X] (RatFunc K) γ = algebraMap K[X] (RatFunc K) δ * β t := by
    intro t
    by_cases ht : t ∈ Finset.range D
    · obtain ⟨γ, hγ⟩ := RingHom.mem_rangeS.mp (hint t ht)
      exact ⟨γ, fun _ => by rw [hγ, Algebra.smul_def]⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose γ hγ using hγex
  -- `H' = δ(x) g_s^{a_s} - ∑_t γ_t(x) P_s(t)` in `L`
  set R : LR K := ∑ t ∈ Finset.range D, embX (γ t) * stdProd S.G S.a s t with hR
  set H' : LR K := embX δ * S.G s ^ S.a s - R with hH'
  have hε : eps f g hf H' = 0 := by
    have e1 : ∀ t ∈ Finset.range D, eps f g hf (embX (γ t) * stdProd S.G S.a s t) =
        substF f hn (algebraMap K[X] (RatFunc K) δ) * (substF f hn (β t) * S.b t) := by
      intro t ht
      rw [map_mul, eps_embX f g hf hn, hγ t ht, map_mul, mul_assoc]
    rw [hH', map_sub, map_mul, map_pow, eps_embX f g hf hn, hR, map_sum, Finset.sum_congr rfl e1,
      ← Finset.mul_sum, ← hβ, sub_self]
  have hRy : ∀ w ∈ R.coeff.support, yd w < D := by
    intro w hw
    have hne := Finsupp.mem_support_iff.mp hw
    rw [hR, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨t, ht, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have htD := Finset.mem_range.mp ht
    have hP := monicY_stdProd ha hmon (k := s) (t := t) htD
    have := yd_le_of_mem_embX_mul hP.1 (Finsupp.mem_support_iff.mpr h1)
    omega
  have hH'y : ∀ v ∈ H'.coeff.support, yd v ≤ D := by
    intro v hv
    have hne := Finsupp.mem_support_iff.mp hv
    rw [hH', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hne
    by_cases h1 : (embX δ * S.G s ^ S.a s).coeff v = 0
    · rw [h1, zero_sub, neg_ne_zero] at hne
      exact (hRy v (Finsupp.mem_support_iff.mpr hne)).le
    · exact yd_le_of_mem_embX_mul hGa.1 (Finsupp.mem_support_iff.mpr h1)
  have hH'top : H'.coeff (mon D (δ.natDegree : ℤ)) ≠ 0 := by
    rw [hH', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_embX_mul_top hGa, coeff_embX]
    have hR0 : R.coeff (mon D (δ.natDegree : ℤ)) = 0 := by
      by_contra h0
      have := hRy _ (Finsupp.mem_support_iff.mpr h0)
      rw [yd_mon] at this
      omega
    rw [hR0, sub_zero]
    have h1 : δ.coeff δ.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hδ0
    simpa using h1
  -- `H = x^M H'` lies in `K[x][y]`
  set M : ℕ := H'.coeff.support.sup (fun w => (xe w).natAbs) with hM
  set H : LR K := xpowL (M : ℤ) * H' with hHdef
  have hHpos : IsPoly H := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
    have hu' : u = mon 0 (M : ℤ) := mem_support_single_eq hu
    rw [hu', xe_add, xe_mon]
    have h1 : (xe v).natAbs ≤ M := Finset.le_sup (f := fun w => (xe w).natAbs) hv
    have h2 : -xe v ≤ ((xe v).natAbs : ℤ) := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have h3 : (((xe v).natAbs : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1
    linarith
  have hεH : eps f g hf H = 0 := by rw [hHdef, map_mul, hε, mul_zero]
  obtain ⟨H₀, hH₀⟩ := exists_embL_of_isPoly hHpos
  have hQ : Q ∣ H₀ := hdvd H₀ (by rw [hH₀]; exact hεH)
  have hH0ne : H₀ ≠ 0 := by
    intro h0
    have hHc : H.coeff (mon 0 (M : ℤ) + mon D (δ.natDegree : ℤ)) = 0 := by
      rw [← hH₀, h0, map_zero]
      simp
    rw [hHdef, coeff_xpowL_mul] at hHc
    exact hH'top hHc
  have hH0deg : H₀.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_contra hne
    have hc : (embL H₀ : LR K).coeff (mon j ((H₀.coeff j).natDegree : ℤ)) ≠ 0 := by
      rw [coeff_embL, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
      exact leadingCoeff_ne_zero.mpr hne
    rw [hH₀] at hc
    have hmem := Finsupp.mem_support_iff.mpr hc
    rw [hHdef] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := exists_add_of_mem_support_mul hmem
    have hu' : u = mon 0 (M : ℤ) := mem_support_single_eq hu
    have hyv : yd v ≤ D := hH'y v hv
    have := congrArg yd huv
    rw [yd_add, hu', yd_mon, yd_mon] at this
    omega
  exact (Polynomial.natDegree_le_of_dvd hQ hH0ne).trans hH0deg

end Rel

end AMS
