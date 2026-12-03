-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, AMS formalization, session 4, file 1. Written by Claude Sonnet 5.5: the positive triangular expansion.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.L6Core

/-!
# Positive triangular expansion (PROOF_L4_L6.md 1.8(b))

If `h ∈ K[x][y]` has `y`-degree `< D ≤ D_{k+1}` and the `g_l` (`l ≤ k`) are positive and monic, then
`h = ∑ c u • S_k(u)` with `c u ≠ 0 → 0 ≤ xe u`: `AMS.exists_stdComb_pos`.
-/

open Polynomial AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

theorem isPoly_smul (c : K) {p : LR K} (hp : IsPoly p) : IsPoly (c • p) := by
  intro w hw
  exact hp w (Finsupp.support_smul hw)

theorem isPoly_sub {p q : LR K} (hp : IsPoly p) (hq : IsPoly q) : IsPoly (p - q) := by
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h | h
  · exact hp w h
  · exact hq w h

theorem isPoly_sum {ι : Type*} (s : Finset ι) (F : ι → LR K) (hF : ∀ i ∈ s, IsPoly (F i)) :
    IsPoly (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w hw; simp at hw
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPoly_add (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem exists_stdComb_pos_aux {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) (hpos : ∀ l ≤ k, IsPoly (G l)) (j : ℕ) :
    ∀ h : LR K, j ≤ Dr a (k + 1) → IsPoly h → (∀ w ∈ h.coeff.support, yd w < j) →
      ∃ (T : Finset Mon) (c : Mon → K), (∀ u ∈ T, yd u < j) ∧ (∀ u ∈ T, c u ≠ 0 → 0 ≤ xe u) ∧
        h = stdComb G a k T c := by
  classical
  induction j with
  | zero =>
    intro h _ _ hh
    refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
    have : h = 0 := by
      apply AddMonoidAlgebra.ext
      ext w
      by_contra hne
      have := hh w (Finsupp.mem_support_iff.mpr (by simpa using hne))
      omega
    simp [this, stdComb]
  | succ j ih =>
    intro h hj hP hh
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
    have hh'P : IsPoly h' := by
      rw [hh']
      refine isPoly_sub hP (isPoly_sum _ _ fun u hu => isPoly_smul _ ?_)
      exact isPoly_stdMon hpos (hP u (hSmem u hu).1)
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
    obtain ⟨T', c', hT', hpc', hrep⟩ := ih h' (by omega) hh'P hlt
    refine ⟨T' ∪ S, fun u => if yd u = j then h.coeff u else c' u, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with h6 | h6
      · have := hT' u h6; omega
      · have := (hSmem u h6).2; omega
    · intro u hu hc
      rcases Finset.mem_union.mp hu with h6 | h6
      · have h7 := hT' u h6
        have h8 : (if yd u = j then h.coeff u else c' u) = c' u := by
          rw [if_neg (by omega)]
        simp only at hc
        rw [h8] at hc
        exact hpc' u h6 hc
      · have h7 := (hSmem u h6).1
        exact hP u h7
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

/-- 1.8(b): the positive triangular expansion. -/
theorem exists_stdComb_pos {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) (hpos : ∀ l ≤ k, IsPoly (G l)) {D : ℕ}
    (hD : D ≤ Dr a (k + 1)) {h : LR K} (hP : IsPoly h) (hh : ∀ w ∈ h.coeff.support, yd w < D) :
    ∃ (T : Finset Mon) (c : Mon → K), (∀ u ∈ T, yd u < D) ∧ (∀ u ∈ T, c u ≠ 0 → 0 ≤ xe u) ∧
      h = stdComb G a k T c :=
  exists_stdComb_pos_aux ha hmon hpos D h hD hP hh

end AMS
