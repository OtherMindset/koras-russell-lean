-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 3: standard monomials in L.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap

/-!
# Standard monomials `S_k(u) = x ^ (xe u) * P_k(yd u)` in `L = K[x, x⁻¹][y]` (Makar-Limanov, Lemma 3(b))

* `stdProd G a k t = ∏_{l ≤ k} G l ^ digit_l(t)`, `stdMon`, `stdComb`.
* `monicY_stdProd`, `coeff_stdMon`: `P_k(t)` is monic of `y`-degree `t`; the leading monomial of `S_k(u)` is `u`.
* `monicY_of_rec`: the recursion `g_{k+1} = g_k ^ a_k - r_k` keeps `g_k` monic of `y`-degree `D_k`.
* `exists_stdComb`: triangular expansion in standard monomials.
* `monicY_embL`: the image of a monic `Q ∈ K[x][y]` is monic in `y`.
-/

open Polynomial AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

/-- The `f`-free standard monomial with index `t`: `P_k(t) = ∏_{l ≤ k} g_l ^ digit_l(t)`. -/
noncomputable def stdProd (G : ℕ → LR K) (a : ℕ → ℕ) (k t : ℕ) : LR K :=
  ∏ l ∈ Finset.range (k + 1), G l ^ digit a l t

/-- The standard monomial `S_k(u) = x ^ (xe u) * P_k(yd u)`; its leading monomial is `u`. -/
noncomputable def stdMon (G : ℕ → LR K) (a : ℕ → ℕ) (k : ℕ) (u : Mon) : LR K :=
  xpowL (xe u) * stdProd G a k (yd u)

/-- `r = ∑_{u ∈ T} c u • S_k(u)`. -/
noncomputable def stdComb (G : ℕ → LR K) (a : ℕ → ℕ) (k : ℕ) (T : Finset Mon) (c : Mon → K) :
    LR K :=
  ∑ u ∈ T, c u • stdMon G a k u

theorem coeff_xpowL_mul (e : ℤ) (P : LR K) (w : Mon) :
    (xpowL e * P).coeff (mon 0 e + w) = P.coeff w := by
  have := coeff_mul_of_pairs (h₁ := xpowL e) (h₂ := P) (w := mon 0 e + w) {(mon 0 e, w)}
    (by simp) (by
      intro u hu v hv huv
      have hu' : u = mon 0 e := mem_support_single_eq hu
      subst hu'
      have : v = w := add_left_cancel huv
      simp [this])
  rw [this, Finset.sum_singleton]
  simp [xpowL]

theorem monicY_yL : MonicY 1 (yL : LR K) := by
  refine ⟨fun w hw => ?_, fun i => ?_⟩
  · have := mem_support_single_eq hw
    subst this
    simp
  · unfold yL
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg hi, if_neg]
      intro h
      apply hi
      have := congrArg xe h
      simpa using this.symm

theorem monicY_prod_aux {a : ℕ → ℕ} {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) (t j : ℕ) (hj : j ≤ k + 1) :
    MonicY (∑ l ∈ Finset.range j, digit a l t * Dr a l) (∏ l ∈ Finset.range j, G l ^ digit a l t) := by
  induction j with
  | zero => simpa using monicY_one
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 := monicY_pow (hmon j (by omega)) (digit a j t)
    rw [Nat.mul_comm] at h1
    exact MonicY.mul (ih (by omega)) h1

/-- 1.4(b): `P_k(t)` is monic of `y`-degree `t`. -/
theorem monicY_stdProd {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {t : ℕ} (ht : t < Dr a (k + 1)) :
    MonicY t (stdProd G a k t) := by
  have := monicY_prod_aux hmon t (k + 1) le_rfl
  rw [sum_digit_mul_Dr ha ht] at this
  exact this

/-- 1.4(c) / 3.6: the index of a standard monomial is its leading monomial, with coefficient 1. -/
theorem coeff_stdMon {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {u : Mon} (hu : yd u < Dr a (k + 1)) :
    (stdMon G a k u).coeff u = 1 ∧ ∀ w ∈ (stdMon G a k u).coeff.support, w ≤ u := by
  have hP := monicY_stdProd ha hmon hu
  have hu' : u = mon 0 (xe u) + mon (yd u) 0 := by apply mon_ext_yx <;> simp
  constructor
  · have := coeff_xpowL_mul (xe u) (stdProd G a k (yd u)) (mon (yd u) 0)
    rw [← hu'] at this
    unfold stdMon
    rw [this, hP.coeff_top]
  · intro w hw
    unfold stdMon at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_add_of_mem_support_mul hw
    have hx' : x = mon 0 (xe u) := mem_support_single_eq hx
    subst hx'
    obtain ⟨y1, y2⟩ := monicY_top_of_mem hP hy
    rw [le_iff_yx]
    simp only [yd_add, xe_add, yd_mon, xe_mon]
    by_cases hyy : yd y = yd u
    · have := y2 hyy; omega
    · omega

theorem coeff_stdMon_top {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {u : Mon} (hu : yd u < Dr a (k + 1)) (i : ℤ) :
    (stdMon G a k u).coeff (mon (yd u) i) = if i = xe u then 1 else 0 := by
  have hP := monicY_stdProd ha hmon hu
  have : mon (yd u) i = mon 0 (xe u) + mon (yd u) (i - xe u) := by
    apply mon_ext_yx <;> simp
  unfold stdMon
  rw [this, coeff_xpowL_mul, hP.2]
  by_cases hi : i = xe u
  · simp [hi]
  · rw [if_neg hi, if_neg]
    omega

theorem monicY_sub_low {D : ℕ} {h p : LR K} (hm : MonicY D h)
    (hp : ∀ w ∈ p.coeff.support, yd w < D) : MonicY D (h - p) := by
  have hcoef : ∀ w, (h - p).coeff w = h.coeff w - p.coeff w := fun w => by
    simp [AddMonoidAlgebra.coeff_sub]
  have hp0 : ∀ w, D ≤ yd w → p.coeff w = 0 := fun w hw => by
    by_contra hne
    have := hp w (Finsupp.mem_support_iff.mpr hne)
    omega
  refine ⟨fun w hw => ?_, fun i => ?_⟩
  · have hne := Finsupp.mem_support_iff.mp hw
    rw [hcoef] at hne
    by_contra hlt
    have h1 : h.coeff w = 0 := by
      by_contra h2
      exact hlt (hm.1 w (Finsupp.mem_support_iff.mpr h2))
    rw [h1, hp0 w (by omega)] at hne
    simp at hne
  · rw [hcoef, hm.2 i, hp0 _ (by simp)]
    simp

theorem stdComb_support_yd {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {T : Finset Mon} (c : Mon → K)
    (hT : ∀ u ∈ T, yd u < Dr a (k + 1)) :
    ∀ w ∈ (stdComb G a k T c).coeff.support, yd w < Dr a (k + 1) := by
  intro w hw
  have hne := Finsupp.mem_support_iff.mp hw
  unfold stdComb at hne
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at hne
  obtain ⟨u, hu, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h2 : (stdMon G a k u).coeff w ≠ 0 := by
    intro h0
    apply h1
    simp [h0]
  have := (coeff_stdMon ha hmon (hT u hu)).2 w (Finsupp.mem_support_iff.mpr h2)
  have h3 := (le_iff_yx.mp this)
  have := hT u hu
  omega

/-- 1.4(a) (B7, ML Lemma 3(b)): the recursion keeps `g_k` monic of `y`-degree `D_k`. -/
theorem monicY_of_rec {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (G : ℕ → LR K) (T : ℕ → Finset Mon)
    (c : ℕ → Mon → K) (s : ℕ) (H0 : G 0 = yL)
    (H2 : ∀ k ≤ s, (∀ u ∈ T k, yd u < Dr a (k + 1)) ∧
      G (k + 1) = G k ^ a k - stdComb G a k (T k) (c k)) :
    ∀ k ≤ s + 1, MonicY (Dr a k) (G k) := by
  have main : ∀ k, k ≤ s + 1 → ∀ l ≤ k, MonicY (Dr a l) (G l) := by
    intro k
    induction k with
    | zero =>
      intro _ l hl
      have : l = 0 := by omega
      subst this
      rw [Dr_zero, H0]
      exact monicY_yL
    | succ k ih =>
      intro hk l hl
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge l (k + 1) with hlt | hge
      · exact ih' l (by omega)
      · have hl' : l = k + 1 := by omega
        subst hl'
        obtain ⟨hT, hrec⟩ := H2 k (by omega)
        rw [hrec, Dr_succ]
        exact monicY_sub_low (monicY_pow (ih' k le_rfl) (a k)) (fun w hw => by
          have := stdComb_support_yd ha ih' (c k) hT w hw
          rwa [Dr_succ] at this)
  exact fun k hk => main k hk k le_rfl

theorem exists_stdComb_aux {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) (j : ℕ) :
    ∀ h : LR K, j ≤ Dr a (k + 1) → (∀ w ∈ h.coeff.support, yd w < j) →
      ∃ (T : Finset Mon) (c : Mon → K), (∀ u ∈ T, yd u < j) ∧ h = stdComb G a k T c := by
  classical
  induction j with
  | zero =>
    intro h _ hh
    refine ⟨∅, fun _ => 0, by simp, ?_⟩
    have : h = 0 := by
      apply AddMonoidAlgebra.ext
      ext w
      by_contra hne
      have := hh w (Finsupp.mem_support_iff.mpr (by simpa using hne))
      omega
    simp [this, stdComb]
  | succ j ih =>
    intro h hj hh
    set S : Finset Mon := h.coeff.support.filter (fun w => yd w = j) with hSdef
    have hSmem : ∀ u ∈ S, u ∈ h.coeff.support ∧ yd u = j := fun u hu => by
      rw [hSdef, Finset.mem_filter] at hu
      exact hu
    have hSu : ∀ u ∈ S, yd u < Dr a (k + 1) := fun u hu => by
      have := (hSmem u hu).2; omega
    set h' : LR K := h - ∑ u ∈ S, h.coeff u • stdMon G a k u with hh'
    have hcoef : ∀ w, h'.coeff w = h.coeff w - ∑ u ∈ S, h.coeff u * (stdMon G a k u).coeff w := by
      intro w
      rw [hh', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
        Finsupp.finset_sum_apply]
      simp
    have hz : ∀ w, yd w = j → h'.coeff w = 0 := by
      intro w hw
      rw [hcoef]
      have hterm : ∀ u ∈ S, u ≠ w → h.coeff u * (stdMon G a k u).coeff w = 0 := by
        intro u hu hne
        have hy := (hSmem u hu).2
        have : w = mon (yd u) (xe w) := by rw [hy, ← hw]; exact eq_mon_of_yd rfl
        rw [this, coeff_stdMon_top ha hmon (hSu u hu), if_neg, mul_zero]
        intro hx
        apply hne
        exact mon_ext_yx (by rw [hy, hw]) hx.symm
      rw [Finset.sum_eq_single w hterm]
      · by_cases hwS : w ∈ S
        · have e := coeff_stdMon_top ha hmon (hSu w hwS) (xe w)
          rw [← eq_mon_of_yd (rfl : yd w = yd w)] at e
          rw [e]
          simp
        · have : h.coeff w = 0 := by
            by_contra hne
            exact hwS (by rw [hSdef, Finset.mem_filter]; exact ⟨Finsupp.mem_support_iff.mpr hne, hw⟩)
          simp [this]
      · intro hwS
        have : h.coeff w = 0 := by
          by_contra hne
          exact hwS (by rw [hSdef, Finset.mem_filter]; exact ⟨Finsupp.mem_support_iff.mpr hne, hw⟩)
        simp [this]
    have hlt : ∀ w ∈ h'.coeff.support, yd w < j := by
      intro w hw
      have hne := Finsupp.mem_support_iff.mp hw
      have hle : yd w ≤ j := by
        rw [hcoef] at hne
        by_cases h1 : h.coeff w = 0
        · rw [h1, zero_sub, neg_ne_zero] at hne
          obtain ⟨u, hu, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have h3 : (stdMon G a k u).coeff w ≠ 0 := fun h0 => h2 (by simp [h0])
          have h4 := (coeff_stdMon ha hmon (hSu u hu)).2 w (Finsupp.mem_support_iff.mpr h3)
          have := le_iff_yx.mp h4
          have := (hSmem u hu).2
          omega
        · have := hh w (Finsupp.mem_support_iff.mpr h1)
          omega
      rcases lt_or_eq_of_le hle with h5 | h5
      · exact h5
      · exact absurd (hz w h5) hne
    obtain ⟨T', c', hT', hrep⟩ := ih h' (by omega) hlt
    refine ⟨T' ∪ S, fun u => if yd u = j then h.coeff u else c' u, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with h6 | h6
      · have := hT' u h6; omega
      · have := (hSmem u h6).2; omega
    · have hdisj : Disjoint T' S := by
        rw [Finset.disjoint_left]
        intro u h6 h7
        have := hT' u h6
        have := (hSmem u h7).2
        omega
      unfold stdComb
      rw [Finset.sum_union hdisj]
      have e1 : ∑ u ∈ T', (fun u => if yd u = j then h.coeff u else c' u) u • stdMon G a k u =
          stdComb G a k T' c' := by
        unfold stdComb
        apply Finset.sum_congr rfl
        intro u hu
        have := hT' u hu
        simp only
        rw [if_neg (by omega)]
      have e2 : ∑ u ∈ S, (fun u => if yd u = j then h.coeff u else c' u) u • stdMon G a k u =
          ∑ u ∈ S, h.coeff u • stdMon G a k u := by
        apply Finset.sum_congr rfl
        intro u hu
        simp only
        rw [if_pos (hSmem u hu).2]
      rw [e1, e2, ← hrep, hh']
      abel

/-- 1.8 in `L` (B7): an element of `y`-degree `< D ≤ D_{k+1}` is a `K`-combination of
`k`-standard monomials `x^i P_k(t)`, `t < D` (triangular expansion, Laurent coefficients). -/
theorem exists_stdComb {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {D : ℕ} (hD : D ≤ Dr a (k + 1)) {h : LR K}
    (hh : ∀ w ∈ h.coeff.support, yd w < D) :
    ∃ (T : Finset Mon) (c : Mon → K), (∀ u ∈ T, yd u < D) ∧ h = stdComb G a k T c :=
  exists_stdComb_aux ha hmon D h hD hh

/-- Coefficients of `embL H`: `x^i y^j` has coefficient `[x^i] (H_j)` for `i ≥ 0`, and `0` for `i < 0`. -/
theorem coeff_embL (H : K[X][X]) (j : ℕ) (i : ℤ) :
    (embL H : LR K).coeff (mon j i) = if 0 ≤ i then (H.coeff j).coeff i.toNat else 0 := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    by_cases hi : 0 ≤ i <;> simp [hi]
  | monomial j₀ q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : (monomial j₀ (p + q) : K[X][X]) = monomial j₀ p + monomial j₀ q := by
        rw [map_add]
      rw [e, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add,
        Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial i₀ c =>
      rw [embL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Polynomial.coeff_monomial]
      by_cases hj : j₀ = j
      · subst hj
        by_cases hi : 0 ≤ i
        · by_cases hii : i₀ = i.toNat
          · have : mon j₀ (i₀ : ℤ) = mon j₀ i := by
              congr 2; omega
            simp [this, hii, hi, Polynomial.coeff_monomial]
          · have : ¬ mon j₀ (i₀ : ℤ) = mon j₀ i := by
              intro h; apply hii
              have := congrArg xe h
              simp at this; omega
            simp [this, hii, hi, Polynomial.coeff_monomial]
        · have : ¬ mon j₀ (i₀ : ℤ) = mon j₀ i := by
            intro h
            have := congrArg xe h
            simp at this; omega
          simp [this, hi, Polynomial.coeff_monomial]
      · have : ¬ mon j₀ (i₀ : ℤ) = mon j i := by
          intro h
          have := congrArg yd h
          simp at this; exact hj this
        simp [this, hj]

/-- `embL` of a monic `Q ∈ K[x][y]` is monic in `y` of the same degree. -/
theorem monicY_embL {Q : K[X][X]} (hQ : Q.Monic) : MonicY Q.natDegree (embL Q : LR K) := by
  refine ⟨fun w hw => ?_, fun i => ?_⟩
  · have hne := Finsupp.mem_support_iff.mp hw
    rw [eq_mon_of_yd (rfl : yd w = yd w), coeff_embL] at hne
    split_ifs at hne with h1
    · have : Q.coeff (yd w) ≠ 0 := fun h0 => hne (by simp [h0])
      exact Polynomial.le_natDegree_of_ne_zero this
    · exact absurd rfl hne
  · rw [coeff_embL, Polynomial.Monic.coeff_natDegree hQ]
    by_cases hi : i = 0
    · simp [hi]
    · by_cases h0 : 0 ≤ i
      · rw [if_pos h0, if_neg hi, Polynomial.coeff_one, if_neg]
        omega
      · rw [if_neg h0, if_neg hi]

end AMS
