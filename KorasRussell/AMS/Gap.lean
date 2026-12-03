-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 2: negative monomials and gaps in L.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KorasRussell.AMS.Lring

/-!
# Convolution, largest negative monomials, gaps (Makar-Limanov's Lemma 6, ring-theoretic part)

For `L = K[x, x⁻¹][y]` (`AMS.LR K`, from AMS_Lring):

* `yL`, `xpowL i`: the elements `y` and `x ^ i`.
* `IsNegTop h N`: `N` is the largest monomial of `h` with negative `x`-exponent (`neg h`).
* `GapGe D h γ`: for monic `h` of `y`-degree `D`, every negative monomial `w` has `w + γ ⪯ (D, 0)`.
* `coeff_mul_of_pairs` (3.1(b)), `exists_isNegTop`, `yd_lt_of_isNegTop` (3.2), `gapGe_mul` (3.3),
  `gapGe_xpow` (3.3'), `pow_negTop` (3.4: the largest negative monomial of `h ^ a`; no hypothesis
  on the characteristic, the coefficient is `a • c`).
-/

open AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

/-- `y` in `L`. -/
noncomputable def yL : LR K := single (mon 1 0) 1

/-- `x ^ i` in `L`, `i ∈ ℤ`. -/
noncomputable def xpowL (i : ℤ) : LR K := single (mon 0 i) 1

/-- The lex order on `ℤ × ℤ` (`y`-degree first), for gap arithmetic, where exponents may leave
`ℕ × ℤ`. Every comparison in the proofs unfolds to linear facts about integers (`omega`). -/
def LexLE (u v : ℤ × ℤ) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2)

/-- `N` is the largest negative monomial of `h` (`neg h` in the proof). -/
def IsNegTop (h : LR K) (N : Mon) : Prop :=
  xe N < 0 ∧ h.coeff N ≠ 0 ∧ ∀ m ∈ h.coeff.support, xe m < 0 → m ≤ N

/-- `Gap(h) ≥ γ` for `h` monic of `y`-degree `D`: every negative monomial `w` of `h` has
`w + γ ⪯ (D, 0)`. Vacuous for positive `h`. -/
def GapGe (D : ℕ) (h : LR K) (γ : ℤ × ℤ) : Prop :=
  ∀ m ∈ h.coeff.support, xe m < 0 → LexLE ((yd m : ℤ) + γ.1, xe m + γ.2) ((D : ℤ), 0)

/-- `γ = (D, 0) - N`, the gap of a monic `h` of `y`-degree `D` with `neg h = N`. -/
def gapOf (D : ℕ) (N : Mon) : ℤ × ℤ := ((D : ℤ) - yd N, -xe N)

theorem mon_ext_yx {a b : Mon} (hy : yd a = yd b) (hx : xe a = xe b) : a = b := by
  rw [eq_mon_of_yd (rfl : yd a = yd a), eq_mon_of_yd (rfl : yd b = yd b), hy, hx]

theorem le_iff_yx {a b : Mon} : a ≤ b ↔ yd a < yd b ∨ (yd a = yd b ∧ xe a ≤ xe b) := by
  rcases lt_or_eq_of_le (le_refl a) with _ | _
  all_goals
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · rcases (lt_iff_mon a b).mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, h.2.le⟩
      · subst h; exact Or.inr ⟨rfl, le_rfl⟩
    · intro h
      rcases h with h | h
      · exact ((lt_iff_mon a b).mpr (Or.inl h)).le
      · rcases lt_or_eq_of_le h.2 with h2 | h2
        · exact ((lt_iff_mon a b).mpr (Or.inr ⟨h.1, h2⟩)).le
        · exact (mon_ext_yx h.1 h2).le

theorem monicY_top_of_mem {D : ℕ} {h : LR K} (hm : MonicY D h) {v : Mon} (hv : v ∈ h.coeff.support) :
    yd v ≤ D ∧ (yd v = D → xe v = 0) := by
  refine ⟨hm.1 v hv, fun hy => ?_⟩
  by_contra hx
  have h1 := hm.2 (xe v)
  rw [← eq_mon_of_yd hy, if_neg hx] at h1
  exact (Finsupp.mem_support_iff.mp hv) h1

theorem mem_support_single_eq {m : Mon} {c : K} {b : Mon} (h : b ∈ (single m c : LR K).coeff.support) :
    b = m := by
  by_contra hne
  have : (single m c : LR K).coeff b = 0 := by simp [hne, Finsupp.single_apply, Ne.symm hne]
  exact (Finsupp.mem_support_iff.mp h) this

/-- 3.1(b): the coefficient of a product, from a finite set of pairs containing all active ones
(compare `AddMonoidAlgebra.coeff_mul_antidiag`; AMS_Lring's `coeff_mul_lm_add` is the one-pair case). -/
theorem coeff_mul_of_pairs {h₁ h₂ : LR K} {w : Mon} (Pr : Finset (Mon × Mon))
    (hPr : ∀ p ∈ Pr, p.1 + p.2 = w)
    (hall : ∀ u ∈ h₁.coeff.support, ∀ v ∈ h₂.coeff.support, u + v = w → (u, v) ∈ Pr) :
    (h₁ * h₂).coeff w = ∑ p ∈ Pr, h₁.coeff p.1 * h₂.coeff p.2 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hall _ hp.1.1 _ hp.1.2 hp.2
  · intro p hp hnot
    by_contra hne
    apply hnot
    have hs := hPr p hp
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, hs⟩
    · rw [Finsupp.mem_support_iff]
      intro h0; apply hne; simp [h0]
    · rw [Finsupp.mem_support_iff]
      intro h0; apply hne; simp [h0]

/-- The largest negative monomial exists. -/
theorem exists_isNegTop {h : LR K} (hh : ¬ IsPoly h) : ∃ N : Mon, IsNegTop h N := by
  classical
  have hne : (h.coeff.support.filter (fun m => xe m < 0)).Nonempty := by
    unfold IsPoly at hh
    push_neg at hh
    obtain ⟨m, hm, hneg⟩ := hh
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hneg⟩⟩
  refine ⟨(h.coeff.support.filter (fun m => xe m < 0)).max' hne, ?_⟩
  have hmem := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hmem
  refine ⟨hmem.2, Finsupp.mem_support_iff.mp hmem.1, ?_⟩
  intro m hm hneg
  exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨hm, hneg⟩)

/-- 3.2: for monic `h`, the largest negative monomial has `y`-degree `< D`. -/
theorem yd_lt_of_isNegTop {D : ℕ} {h : LR K} (hm : MonicY D h) {N : Mon} (hN : IsNegTop h N) :
    yd N < D := by
  have hmem : N ∈ h.coeff.support := Finsupp.mem_support_iff.mpr hN.2.1
  obtain ⟨h1, h2⟩ := monicY_top_of_mem hm hmem
  have h3 := hN.1
  by_contra hcon
  have := h2 (by omega)
  omega

/-- 3.3 (ML's gap property (a), monic case). -/
theorem gapGe_mul {D E : ℕ} {h₁ h₂ : LR K} (h₁m : MonicY D h₁) (h₂m : MonicY E h₂) {γ : ℤ × ℤ}
    (g₁ : GapGe D h₁ γ) (g₂ : GapGe E h₂ γ) : GapGe (D + E) (h₁ * h₂) γ := by
  intro w hw hneg
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
  rw [xe_add] at hneg
  rw [yd_add, xe_add]
  obtain ⟨u1, u2⟩ := monicY_top_of_mem h₁m hu
  obtain ⟨v1, v2⟩ := monicY_top_of_mem h₂m hv
  by_cases hxu : xe u < 0
  · have := g₁ u hu hxu
    unfold LexLE at this ⊢
    push_cast
    simp only at this ⊢
    by_cases hyv : yd v = E
    · have := v2 hyv; omega
    · omega
  · have hxv : xe v < 0 := by omega
    have := g₂ v hv hxv
    unfold LexLE at this ⊢
    push_cast
    simp only at this ⊢
    by_cases hyu : yd u = D
    · have := u2 hyu; omega
    · omega

/-- 3.3' (ML's gap property (c)): multiplying by `x ^ i`, `i ≥ 0`. -/
theorem gapGe_xpow {D : ℕ} {h : LR K} (hm : MonicY D h) {γ : ℤ × ℤ} (gh : GapGe D h γ) {i : ℤ}
    (hi : 0 ≤ i) :
    ∀ m ∈ (xpowL i * h).coeff.support, xe m < 0 →
      LexLE ((yd m : ℤ) + γ.1, xe m + γ.2) ((D : ℤ), i) := by
  intro w hw hneg
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
  have hu' : u = mon 0 i := mem_support_single_eq hu
  subst hu'
  rw [xe_add, xe_mon] at hneg
  rw [yd_add, xe_add, xe_mon, yd_mon]
  have := gh v hv (by omega)
  unfold LexLE at this ⊢
  push_cast
  simp only at this ⊢
  omega

theorem monicY_pow {D : ℕ} {h : LR K} (hm : MonicY D h) (a : ℕ) : MonicY (D * a) (h ^ a) := by
  induction a with
  | zero => simpa using monicY_one
  | succ a ih =>
    rw [pow_succ, Nat.mul_succ]
    exact MonicY.mul ih hm

theorem pow_negTop_aux {D : ℕ} {h : LR K} (hm : MonicY D h) {N : Mon} (hN : IsNegTop h N) (a : ℕ) :
    (∀ m ∈ (h ^ (a + 1)).coeff.support, xe m < 0 → m ≤ mon (yd N + a * D) (xe N)) ∧
      (h ^ (a + 1)).coeff (mon (yd N + a * D) (xe N)) = ((a + 1 : ℕ) : K) * h.coeff N := by
  induction a with
  | zero =>
    simp only [zero_mul, add_zero, zero_add, pow_one, Nat.cast_one, one_mul]
    refine ⟨fun m hm' hneg => ?_, ?_⟩
    · have := hN.2.2 m hm' hneg
      have e : mon (yd N) (xe N) = N := (eq_mon_of_yd (rfl : yd N = yd N)).symm
      rw [e]; exact this
    · rw [← eq_mon_of_yd (rfl : yd N = yd N)]
  | succ a ih =>
    obtain ⟨ihb, ihc⟩ := ih
    have hpm := monicY_pow hm (a + 1)
    have hNmem : N ∈ h.coeff.support := Finsupp.mem_support_iff.mpr hN.2.1
    have hNy := yd_lt_of_isNegTop hm hN
    have hNx := hN.1
    constructor
    · intro w hw hneg
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
      rw [xe_add] at hneg
      rw [le_iff_yx, yd_add, xe_add, yd_mon, xe_mon]
      obtain ⟨u1, u2⟩ := monicY_top_of_mem hpm hu
      obtain ⟨v1, v2⟩ := monicY_top_of_mem hm hv
      have e1 : (a + 1 + 1 - 1 : ℕ) = a + 1 := by omega
      have e2 : (a + 1) * D = a * D + D := by ring
      have e3 : D * (a + 1) = a * D + D := by ring
      by_cases hxu : xe u < 0
      · have := ihb u hu hxu
        rw [le_iff_yx, yd_mon, xe_mon] at this
        by_cases hyv : yd v = D
        · have := v2 hyv; omega
        · omega
      · have hxv : xe v < 0 := by omega
        have := hN.2.2 v hv hxv
        rw [le_iff_yx] at this
        by_cases hyu : yd u = D * (a + 1)
        · have := u2 hyu; omega
        · omega
    · have e3 : D * (a + 1) = a * D + D := by ring
      have e2 : (a + 1) * D = a * D + D := by ring
      have hP1 : mon (D * (a + 1)) 0 + N = mon (yd N + (a + 1) * D) (xe N) := by
        apply mon_ext_yx <;> simp <;> ring
      have hP2 : mon (yd N + a * D) (xe N) + mon D 0 = mon (yd N + (a + 1) * D) (xe N) := by
        apply mon_ext_yx <;> simp <;> ring
      have hne : (mon (D * (a + 1)) 0, N) ≠ (mon (yd N + a * D) (xe N), mon D 0) := by
        intro h'
        have := congrArg (fun p => xe p.1) h'
        simp at this
        omega
      rw [pow_succ, coeff_mul_of_pairs (h₁ := h ^ (a + 1)) (h₂ := h)
        {(mon (D * (a + 1)) 0, N), (mon (yd N + a * D) (xe N), mon D 0)}]
      · rw [Finset.sum_pair hne]
        simp only
        rw [hpm.coeff_top, ihc, hm.coeff_top]
        push_cast
        ring
      · intro p hp
        rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hP1
        · exact hP2
      · intro u hu v hv huv
        obtain ⟨u1, u2⟩ := monicY_top_of_mem hpm hu
        obtain ⟨v1, v2⟩ := monicY_top_of_mem hm hv
        have hxs := congrArg xe huv
        rw [xe_add, xe_mon] at hxs
        have hy := congrArg yd huv
        rw [yd_add, yd_mon] at hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxv : xe v < 0
        · have := hN.2.2 v hv hxv
          rw [le_iff_yx] at this
          left
          have hyu : yd u = D * (a + 1) := by omega
          have hxu := u2 hyu
          have hyv : yd v = yd N := by omega
          have hxv' : xe v = xe N := by omega
          refine Prod.ext (mon_ext_yx (by simp [hyu]) (by simp [hxu])) (mon_ext_yx hyv.symm.symm hxv')
        · have hxu : xe u < 0 := by omega
          have := ihb u hu hxu
          rw [le_iff_yx, yd_mon, xe_mon] at this
          right
          have hyv : yd v = D := by omega
          have hxv0 := v2 hyv
          have hyu : yd u = yd N + a * D := by omega
          have hxu' : xe u = xe N := by omega
          refine Prod.ext (mon_ext_yx (by simp [hyu]) (by simp [hxu'])) (mon_ext_yx (by simp [hyv]) (by simp [hxv0]))

/-- 3.4 (ML's gap property (b)): the largest negative monomial of `h ^ a` is
`N_a = N + ((a - 1) D, 0)`, with coefficient `a • c`. Holds in every characteristic; `N_a` is a
monomial of `h ^ a` iff `(a : K) ≠ 0` — the only use of characteristic 0. -/
theorem pow_negTop {D : ℕ} {h : LR K} (hm : MonicY D h) {N : Mon} (hN : IsNegTop h N) {a : ℕ}
    (ha : 0 < a) :
    (∀ m ∈ (h ^ a).coeff.support, xe m < 0 → m ≤ mon (yd N + (a - 1) * D) (xe N)) ∧
      (h ^ a).coeff (mon (yd N + (a - 1) * D) (xe N)) = (a : K) * h.coeff N := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simpa using pow_negTop_aux hm hN a'

end AMS
