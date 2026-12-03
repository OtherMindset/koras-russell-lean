-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, Opus file 1: Makar-Limanov's Lemma 6, abstract form.
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std

/-!
# Makar-Limanov's Lemma 6 in abstract form (blueprint B11; PROOF_L4_L6.md, Part 3)

In `L = K[x, x⁻¹][y]` (`AMS.LR K`): a sequence `g_0 = y, g_{k+1} = g_k ^ a_k - r_k`, where `r_k` is a
`K`-combination of `k`-standard monomials inside the windows `m_{k+1} < wt_k(u) ≤ a_k m_k`, whose last term
`g_{s+1}` lies in `K[x][y]`, has all its terms in `K[x][y]`, provided `(a_k : K) ≠ 0` for `k ≤ s`.
No evaluation map and no degree theory of `K(z)` is used.

* `step_pos` (3.8): the step when `g_0, …, g_k` lie in `K[x][y]`.
* `step_neg` (3.9): the step when `g_k` has largest negative monomial `N` with `wt_k(N) > m_k`
  and gaps `≥ (D_k, 0) - N`; the only use of `(a_k : K) ≠ 0`.
* `lemma6_abstract` (3.10): hypotheses (H0)–(H7) of PROOF_L4_L6.md imply that every `g_k` is in `K[x][y]`.
-/

open AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

section Positive

theorem isPoly_one : IsPoly (1 : LR K) := by
  rw [AddMonoidAlgebra.one_def]
  exact isPoly_single _ _ (le_of_eq (by rw [← mon_zero, xe_mon]))

theorem isPoly_mul {p q : LR K} (hp : IsPoly p) (hq : IsPoly q) : IsPoly (p * q) := by
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_support_mul hw
  rw [xe_add]
  have := hp u hu
  have := hq v hv
  omega

theorem isPoly_pow {p : LR K} (hp : IsPoly p) (j : ℕ) : IsPoly (p ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact isPoly_one
  | succ j ih => rw [pow_succ]; exact isPoly_mul ih hp

/-- A standard monomial with `x`-exponent `≥ 0` built from positive `g_l` is positive. -/
theorem isPoly_stdMon {G : ℕ → LR K} {a : ℕ → ℕ} {k : ℕ} (hpos : ∀ l ≤ k, IsPoly (G l)) {u : Mon}
    (hx : 0 ≤ xe u) : IsPoly (stdMon G a k u) := by
  unfold stdMon stdProd xpowL
  refine isPoly_mul (isPoly_single _ _ (by rw [xe_mon]; exact hx)) ?_
  refine Finset.prod_induction _ IsPoly (fun p q hp hq => isPoly_mul hp hq) isPoly_one ?_
  intro l hl
  exact isPoly_pow (hpos l (by have := Finset.mem_range.mp hl; omega)) _

end Positive

section Gaps

theorem gapGe_of_isPoly {D : ℕ} {h : LR K} (hp : IsPoly h) (γ : ℤ × ℤ) : GapGe D h γ := by
  intro w hw hneg
  have := hp w hw
  omega

/-- `Gap(h) ≥ (D, 0) - neg(h)`, by the definition of the largest negative monomial. -/
theorem gapGe_of_isNegTop {D : ℕ} {h : LR K} {N : Mon} (hN : IsNegTop h N) :
    GapGe D h (gapOf D N) := by
  intro w hw hneg
  have h1 := le_iff_yx.mp (hN.2.2 w hw hneg)
  unfold LexLE gapOf
  simp only
  omega

/-- `Gap(h) ≥ γ` is antitone in `γ`. -/
theorem GapGe.mono {D : ℕ} {h : LR K} {γ γ' : ℤ × ℤ} (hg : GapGe D h γ) (hle : LexLE γ' γ) :
    GapGe D h γ' := by
  intro w hw hneg
  have := hg w hw hneg
  unfold LexLE at this hle ⊢
  omega

theorem gapGe_pow {D : ℕ} {h : LR K} (hm : MonicY D h) {γ : ℤ × ℤ} (gh : GapGe D h γ) (j : ℕ) :
    GapGe (D * j) (h ^ j) γ := by
  induction j with
  | zero => rw [pow_zero]; exact gapGe_of_isPoly isPoly_one γ
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    exact gapGe_mul (monicY_pow hm j) hm ih gh

theorem gapGe_prod_aux {a : ℕ → ℕ} {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {γ : ℤ × ℤ} (hgap : ∀ l ≤ k, GapGe (Dr a l) (G l) γ)
    (t j : ℕ) (hj : j ≤ k + 1) :
    GapGe (∑ l ∈ Finset.range j, digit a l t * Dr a l) (∏ l ∈ Finset.range j, G l ^ digit a l t) γ := by
  induction j with
  | zero => simpa using gapGe_of_isPoly (D := 0) isPoly_one γ
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 := gapGe_pow (hmon j (by omega)) (hgap j (by omega)) (digit a j t)
    rw [Nat.mul_comm] at h1
    have m1 := monicY_prod_aux hmon t j (by omega)
    have m2 := monicY_pow (hmon j (by omega)) (digit a j t)
    rw [Nat.mul_comm] at m2
    exact gapGe_mul m1 m2 (ih (by omega)) h1

/-- 3.5: if `Gap(g_l) ≥ γ` for `l ≤ k`, every negative monomial `w` of a standard monomial `S_k(u)` with
`xe u ≥ 0` satisfies `w + γ ⪯ u`. -/
theorem stdMon_gap {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {G : ℕ → LR K} {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {γ : ℤ × ℤ} (hgap : ∀ l ≤ k, GapGe (Dr a l) (G l) γ)
    {u : Mon} (hu : yd u < Dr a (k + 1)) (hx : 0 ≤ xe u) :
    ∀ w ∈ (stdMon G a k u).coeff.support, xe w < 0 →
      LexLE ((yd w : ℤ) + γ.1, xe w + γ.2) ((yd u : ℤ), xe u) := by
  have hg := gapGe_prod_aux hmon hgap (yd u) (k + 1) le_rfl
  rw [sum_digit_mul_Dr ha hu] at hg
  exact gapGe_xpow (monicY_stdProd ha hmon hu) hg hx

end Gaps

section Comb

theorem coeff_sub_stdComb (h : LR K) (G : ℕ → LR K) (a : ℕ → ℕ) (k : ℕ) (T : Finset Mon)
    (c : Mon → K) (w : Mon) :
    (h - stdComb G a k T c).coeff w = h.coeff w - ∑ u ∈ T, c u * (stdMon G a k u).coeff w := by
  unfold stdComb
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp

theorem mem_support_sub_stdComb {h : LR K} {G : ℕ → LR K} {a : ℕ → ℕ} {k : ℕ} {T : Finset Mon}
    {c : Mon → K} {w : Mon} (hw : w ∈ (h - stdComb G a k T c).coeff.support) :
    w ∈ h.coeff.support ∨ ∃ u ∈ T, c u ≠ 0 ∧ w ∈ (stdMon G a k u).coeff.support := by
  have hne := Finsupp.mem_support_iff.mp hw
  rw [coeff_sub_stdComb] at hne
  by_cases h1 : h.coeff w = 0
  · right
    rw [h1, zero_sub, neg_ne_zero] at hne
    obtain ⟨u, hu, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨u, hu, fun h0 => h2 (by rw [h0, zero_mul]), ?_⟩
    rw [Finsupp.mem_support_iff]
    intro h0
    exact h2 (by rw [h0, mul_zero])
  · exact Or.inl (Finsupp.mem_support_iff.mpr h1)

/-- Recognizing the largest negative monomial of `h - r`. -/
theorem isNegTop_sub_stdComb {h : LR K} {G : ℕ → LR K} {a : ℕ → ℕ} {k : ℕ} {T : Finset Mon}
    {c : Mon → K} {N : Mon} (hneg : xe N < 0) (hcoef : (h - stdComb G a k T c).coeff N ≠ 0)
    (hh : ∀ w ∈ h.coeff.support, xe w < 0 → w ≤ N)
    (hS : ∀ u ∈ T, c u ≠ 0 → ∀ w ∈ (stdMon G a k u).coeff.support, xe w < 0 → w ≤ N) :
    IsNegTop (h - stdComb G a k T c) N := by
  refine ⟨hneg, hcoef, fun w hw hwx => ?_⟩
  rcases mem_support_sub_stdComb hw with h1 | ⟨u, hu, hcu, h1⟩
  · exact hh w h1 hwx
  · exact hS u hu hcu w h1 hwx

/-- The coefficient of `h - r` at the largest active negative index `u'`, when `h` and the
nonnegative indices do not reach `u'`: it is `-c(u')`. -/
theorem coeff_at_top_index {h : LR K} {G : ℕ → LR K} {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {k : ℕ}
    (hmon : ∀ l ≤ k, MonicY (Dr a l) (G l)) {T : Finset Mon} (hT : ∀ u ∈ T, yd u < Dr a (k + 1))
    {c : Mon → K} {u' : Mon} (hu'T : u' ∈ T) (hh : h.coeff u' = 0)
    (hpos : ∀ u ∈ T, c u ≠ 0 → 0 ≤ xe u → (stdMon G a k u).coeff u' = 0)
    (hmax : ∀ u ∈ T, c u ≠ 0 → xe u < 0 → u ≤ u') :
    (h - stdComb G a k T c).coeff u' = - c u' := by
  rw [coeff_sub_stdComb, hh, zero_sub, Finset.sum_eq_single_of_mem u' hu'T,
    (coeff_stdMon ha hmon (hT u' hu'T)).1, mul_one]
  intro u hu hne
  by_cases hcu : c u = 0
  · rw [hcu, zero_mul]
  by_cases hx : 0 ≤ xe u
  · rw [hpos u hu hcu hx, mul_zero]
  · have h0 : (stdMon G a k u).coeff u' = 0 := by
      by_contra h1
      have h2 := (coeff_stdMon ha hmon (hT u hu)).2 u' (Finsupp.mem_support_iff.mpr h1)
      exact hne (le_antisymm (hmax u hu hcu (by omega)) h2)
    rw [h0, mul_zero]

/-- `N* = N + ((a_k - 1) D_k, 0)`: its `y`-degree is `< D_{k+1}` and (1.3(e)) its weight is
`wt_k(N) + (a_k - 1) m_k`. -/
theorem star_spec (n : ℕ) {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (m : ℕ → ℤ) {k : ℕ} {N : Mon}
    (hNy : yd N < Dr a k) :
    yd (mon (yd N + (a k - 1) * Dr a k) (xe N)) < Dr a (k + 1) ∧
      wt n a m k (mon (yd N + (a k - 1) * Dr a k) (xe N)) =
        wt n a m k N + ((a k : ℤ) - 1) * m k := by
  refine ⟨?_, ?_⟩
  · rw [yd_mon, Dr_succ]
    obtain ⟨b, hb⟩ : ∃ b, a k = b + 1 := ⟨a k - 1, by have := ha k; omega⟩
    rw [hb, Nat.add_sub_cancel]
    have e : Dr a k * (b + 1) = b * Dr a k + Dr a k := by ring
    rw [e]
    omega
  · have := wt_shift n ha m hNy (xe N)
    rwa [← eq_mon_of_yd (rfl : yd N = yd N)] at this

end Comb

/-- 3.8: the step when `g_0, …, g_k` are positive (no use of the characteristic). Either `g_{k+1}`
is positive, or its largest negative monomial is an active index of `r_k`. -/
theorem step_pos {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (G : ℕ → LR K) (k : ℕ) (T : Finset Mon)
    (c : Mon → K)
    (hmon : ∀ l ≤ k + 1, MonicY (Dr a l) (G l))
    (hT : ∀ u ∈ T, yd u < Dr a (k + 1))
    (hrec : G (k + 1) = G k ^ a k - stdComb G a k T c)
    (hpos : ∀ l ≤ k, IsPoly (G l)) :
    IsPoly (G (k + 1)) ∨ ∃ N' : Mon, IsNegTop (G (k + 1)) N' ∧ N' ∈ T ∧ c N' ≠ 0 := by
  classical
  have hmk : ∀ l ≤ k, MonicY (Dr a l) (G l) := fun l hl => hmon l (by omega)
  have hPw : IsPoly (G k ^ a k) := isPoly_pow (hpos k le_rfl) _
  have hPS : ∀ u : Mon, 0 ≤ xe u → IsPoly (stdMon G a k u) := fun u hx => isPoly_stdMon hpos hx
  set NN := T.filter (fun u => c u ≠ 0 ∧ xe u < 0) with hNN
  have hmemNN : ∀ u, u ∈ NN ↔ u ∈ T ∧ c u ≠ 0 ∧ xe u < 0 := fun u => by
    rw [hNN, Finset.mem_filter]
  rcases NN.eq_empty_or_nonempty with hE | hne
  · left
    rw [hrec]
    intro w hw
    rcases mem_support_sub_stdComb hw with h1 | ⟨u, hu, hcu, h1⟩
    · exact hPw w h1
    · by_cases hx : 0 ≤ xe u
      · exact hPS u hx w h1
      · exfalso
        have h2 : u ∈ NN := (hmemNN u).mpr ⟨hu, hcu, by omega⟩
        rw [hE] at h2
        simp at h2
  · right
    obtain ⟨hu'T, hcu', hxu'⟩ := (hmemNN _).mp (Finset.max'_mem NN hne)
    have hle : ∀ u ∈ T, c u ≠ 0 → xe u < 0 → u ≤ NN.max' hne := fun u hu hcu hx =>
      Finset.le_max' NN u ((hmemNN u).mpr ⟨hu, hcu, hx⟩)
    refine ⟨NN.max' hne, ?_, hu'T, hcu'⟩
    rw [hrec]
    have hc := coeff_at_top_index (h := G k ^ a k) ha hmk hT hu'T
      (by
        by_contra h0
        have := hPw _ (Finsupp.mem_support_iff.mpr h0)
        omega)
      (by
        intro u _ _ hx
        by_contra h0
        have := hPS u hx _ (Finsupp.mem_support_iff.mpr h0)
        omega) hle
    refine isNegTop_sub_stdComb hxu' (by rw [hc]; exact neg_ne_zero.mpr hcu') ?_ ?_
    · intro w hw hwx
      have := hPw w hw
      omega
    · intro u hu hcu w hw hwx
      by_cases hx : 0 ≤ xe u
      · have := hPS u hx w hw
        omega
      · exact ((coeff_stdMon ha hmk (hT u hu)).2 w hw).trans (hle u hu hcu (by omega))

/-- 3.9: the step when `g_k` has largest negative monomial `N` with `wt_k(N) > m_k` and all gaps up to
`k` are `≥ γ_k = (D_k, 0) - N`. The new largest negative monomial `N'` is `N* = N + ((a_k - 1) D_k, 0)`
or an active index of `r_k`, and the gap does not increase. Uses `(a k : K) ≠ 0` through 3.4. -/
theorem step_neg (n : ℕ) {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (m : ℕ → ℤ) (G : ℕ → LR K) (k : ℕ)
    (T : Finset Mon) (c : Mon → K)
    (hmon : ∀ l ≤ k + 1, MonicY (Dr a l) (G l))
    (hT : ∀ u ∈ T, yd u < Dr a (k + 1))
    (hrec : G (k + 1) = G k ^ a k - stdComb G a k T c)
    (hup : ∀ u ∈ T, c u ≠ 0 → wt n a m k u ≤ (a k : ℤ) * m k)
    (hK : (a k : K) ≠ 0)
    (N : Mon) (hN : IsNegTop (G k) N) (hwt : m k < wt n a m k N)
    (hgap : ∀ l ≤ k, GapGe (Dr a l) (G l) (gapOf (Dr a k) N)) :
    ∃ N' : Mon, IsNegTop (G (k + 1)) N' ∧
      LexLE (gapOf (Dr a (k + 1)) N') (gapOf (Dr a k) N) ∧
      (N' = mon (yd N + (a k - 1) * Dr a k) (xe N) ∨ (N' ∈ T ∧ c N' ≠ 0)) := by
  classical
  have hmk : ∀ l ≤ k, MonicY (Dr a l) (G l) := fun l hl => hmon l (by omega)
  have hNy : yd N < Dr a k := yd_lt_of_isNegTop (hmk k le_rfl) hN
  have hNx : xe N < 0 := hN.1
  have hD1 : Dr a (k + 1) = Dr a k + (a k - 1) * Dr a k := by
    rw [Dr_succ]
    obtain ⟨b, hb⟩ : ∃ b, a k = b + 1 := ⟨a k - 1, by have := ha k; omega⟩
    rw [hb, Nat.add_sub_cancel]
    ring
  obtain ⟨hsy, hsw⟩ := star_spec n ha m (k := k) hNy
  obtain ⟨hpb, hpc⟩ := pow_negTop (hmk k le_rfl) hN (ha k)
  obtain ⟨Ns, hNs⟩ : ∃ Ns, Ns = mon (yd N + (a k - 1) * Dr a k) (xe N) := ⟨_, rfl⟩
  rw [← hNs] at hsy hsw hpb hpc
  have hNsx : xe Ns < 0 := by rw [hNs, xe_mon]; exact hNx
  -- (a), (b): `N*` is above the upper window, so it is not an active index
  have hwNs : (a k : ℤ) * m k < wt n a m k Ns := by
    rw [hsw]
    have e : (a k : ℤ) * m k = m k + ((a k : ℤ) - 1) * m k := by ring
    rw [e]
    linarith
  have hNsT : ∀ u ∈ T, c u ≠ 0 → u ≠ Ns := fun u hu hcu he => by
    have := hup u hu hcu
    rw [he] at this
    linarith
  -- (c): the power
  have hpc' : (G k ^ a k).coeff Ns ≠ 0 := by rw [hpc]; exact mul_ne_zero hK hN.2.1
  -- (d): negative monomials of nonnegative standard monomials lie below `N*`
  have hposS : ∀ u ∈ T, 0 ≤ xe u → ∀ w ∈ (stdMon G a k u).coeff.support, xe w < 0 → w < Ns := by
    intro u hu hx w hw hwx
    have h1 := stdMon_gap ha hmk hgap (hT u hu) hx w hw hwx
    have h2 := hT u hu
    unfold LexLE gapOf at h1
    simp only at h1
    rw [hNs, lt_iff_mon, yd_mon]
    left
    rw [hD1] at h2
    generalize (a k - 1) * Dr a k = P at h2 ⊢
    omega
  -- (e): negative standard monomials
  have hnegS : ∀ u ∈ T, ∀ w ∈ (stdMon G a k u).coeff.support, w ≤ u := fun u hu =>
    (coeff_stdMon ha hmk (hT u hu)).2
  set NN := T.filter (fun u => c u ≠ 0 ∧ xe u < 0) with hNN
  have hmemNN : ∀ u, u ∈ NN ↔ u ∈ T ∧ c u ≠ 0 ∧ xe u < 0 := fun u => by
    rw [hNN, Finset.mem_filter]
  by_cases hcase : ∀ u ∈ NN, u < Ns
  · -- Case 1: `N*` survives, the gap is unchanged
    refine ⟨Ns, ?_, ?_, Or.inl hNs⟩
    · rw [hrec]
      refine isNegTop_sub_stdComb hNsx ?_ (fun w hw hwx => hpb w hw hwx) ?_
      · rw [coeff_sub_stdComb, Finset.sum_eq_zero, sub_zero]
        · exact hpc'
        intro u hu
        by_cases hcu : c u = 0
        · rw [hcu, zero_mul]
        have h0 : (stdMon G a k u).coeff Ns = 0 := by
          by_contra h1
          have hmem := Finsupp.mem_support_iff.mpr h1
          by_cases hx : 0 ≤ xe u
          · exact lt_irrefl _ (hposS u hu hx Ns hmem hNsx)
          · have h2 := hcase u ((hmemNN u).mpr ⟨hu, hcu, by omega⟩)
            exact lt_irrefl _ (lt_of_le_of_lt (hnegS u hu Ns hmem) h2)
        rw [h0, mul_zero]
      · intro u hu hcu w hw hwx
        by_cases hx : 0 ≤ xe u
        · exact (hposS u hu hx w hw hwx).le
        · exact ((hnegS u hu w hw).trans (hcase u ((hmemNN u).mpr ⟨hu, hcu, by omega⟩)).le)
    · unfold LexLE gapOf
      rw [hNs, hD1]
      simp only [yd_mon, xe_mon]
      right
      refine ⟨?_, le_rfl⟩
      push_cast
      ring
  · -- Case 2: the largest active negative index `u' > N*` survives, the gap drops
    push Not at hcase
    obtain ⟨u0, hu0, hu0le⟩ := hcase
    have hne : NN.Nonempty := ⟨u0, hu0⟩
    obtain ⟨hu'T, hcu', hxu'⟩ := (hmemNN _).mp (Finset.max'_mem NN hne)
    have hle : ∀ u ∈ T, c u ≠ 0 → xe u < 0 → u ≤ NN.max' hne := fun u hu hcu hx =>
      Finset.le_max' NN u ((hmemNN u).mpr ⟨hu, hcu, hx⟩)
    have hNsu' : Ns < NN.max' hne := by
      have h1 := (hmemNN u0).mp hu0
      have h2 : Ns < u0 := lt_of_le_of_ne hu0le (fun h => hNsT u0 h1.1 h1.2.1 h.symm)
      exact lt_of_lt_of_le h2 (Finset.le_max' NN u0 hu0)
    refine ⟨NN.max' hne, ?_, ?_, Or.inr ⟨hu'T, hcu'⟩⟩
    · rw [hrec]
      have hc := coeff_at_top_index (h := G k ^ a k) ha hmk hT hu'T
        (by
          by_contra h0
          have := hpb _ (Finsupp.mem_support_iff.mpr h0) hxu'
          exact absurd this (not_le.mpr hNsu'))
        (by
          intro u hu _ hx
          by_contra h0
          have := hposS u hu hx _ (Finsupp.mem_support_iff.mpr h0) hxu'
          exact lt_irrefl _ (this.trans hNsu')) hle
      refine isNegTop_sub_stdComb hxu' (by rw [hc]; exact neg_ne_zero.mpr hcu') ?_ ?_
      · exact fun w hw hwx => (hpb w hw hwx).trans hNsu'.le
      · intro u hu hcu w hw hwx
        by_cases hx : 0 ≤ xe u
        · exact ((hposS u hu hx w hw hwx).trans hNsu').le
        · exact (hnegS u hu w hw).trans (hle u hu hcu (by omega))
    · have h1 := (lt_iff_mon _ _).mp hNsu'
      rw [hNs, yd_mon, xe_mon] at h1
      have hD1' := hD1
      unfold LexLE gapOf
      simp only
      generalize (a k - 1) * Dr a k = P at h1 hD1'
      omega

/-- **B11 (Makar-Limanov's Lemma 6), abstract form.** PROOF_L4_L6.md, Part 3, hypotheses (H0)–(H7).
No `ε`, no `std_unique`, no `d_k`; the characteristic enters only through `H6`. -/
theorem lemma6_abstract (n : ℕ) (a : ℕ → ℕ) (m : ℕ → ℤ) (s : ℕ) (G : ℕ → LR K)
    (T : ℕ → Finset Mon) (c : ℕ → Mon → K)
    (ha : ∀ k, 0 < a k)
    (H0 : G 0 = yL)
    (H1 : ∀ k ≤ s + 1, MonicY (Dr a k) (G k))
    (H2 : ∀ k ≤ s, (∀ u ∈ T k, yd u < Dr a (k + 1)) ∧
      G (k + 1) = G k ^ a k - stdComb G a k (T k) (c k))
    (H3 : ∀ k ≤ s, ∀ u ∈ T k, c k u ≠ 0 → wt n a m k u ≤ (a k : ℤ) * m k)
    (H4 : ∀ k < s, ∀ u ∈ T k, c k u ≠ 0 → m (k + 1) < wt n a m k u)
    (H5 : ∀ k < s, m (k + 1) < (a k : ℤ) * m k)
    (H6 : ∀ k ≤ s, (a k : K) ≠ 0)
    (H7 : IsPoly (G (s + 1))) :
    ∀ k ≤ s + 1, IsPoly (G k) := by
  -- the invariant Inv(k), k ≤ s (PROOF_L4_L6.md, 3.7–3.9)
  have inv : ∀ k ≤ s, (∀ l ≤ k, IsPoly (G l)) ∨ ∃ N, IsNegTop (G k) N ∧
      (∀ l ≤ k, GapGe (Dr a l) (G l) (gapOf (Dr a k) N)) ∧ m k < wt n a m k N := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      intro l hl
      have : l = 0 := by omega
      subst this
      rw [H0]
      exact isPoly_single _ _ (le_of_eq (xe_mon 1 0).symm)
    | succ k ih =>
      intro hk
      obtain ⟨hTk, hrec⟩ := H2 k (by omega)
      have hmon : ∀ l ≤ k + 1, MonicY (Dr a l) (G l) := fun l hl => H1 l (by omega)
      rcases ih (by omega) with hpos | ⟨N, hN, hgap, hwt⟩
      · rcases step_pos ha G k (T k) (c k) hmon hTk hrec hpos with hP | ⟨N', hN', hN'T, hcN'⟩
        · left
          intro l hl
          rcases Nat.lt_or_ge l (k + 1) with h | h
          · exact hpos l (by omega)
          · have : l = k + 1 := by omega
            subst this
            exact hP
        · right
          refine ⟨N', hN', fun l hl => ?_, ?_⟩
          · rcases Nat.lt_or_ge l (k + 1) with h | h
            · exact gapGe_of_isPoly (hpos l (by omega)) _
            · have : l = k + 1 := by omega
              subst this
              exact gapGe_of_isNegTop hN'
          · rw [wt_succ_of_lt n ha m (hTk N' hN'T)]
            exact H4 k (by omega) N' hN'T hcN'
      · obtain ⟨N', hN', hlex, hor⟩ := step_neg n ha m G k (T k) (c k) hmon hTk hrec
          (H3 k (by omega)) (H6 k (by omega)) N hN hwt hgap
        right
        refine ⟨N', hN', fun l hl => ?_, ?_⟩
        · rcases Nat.lt_or_ge l (k + 1) with h | h
          · exact (hgap l (by omega)).mono hlex
          · have : l = k + 1 := by omega
            subst this
            exact gapGe_of_isNegTop hN'
        · rcases hor with hN'eq | ⟨hN'T, hcN'⟩
          · have hNy := yd_lt_of_isNegTop (H1 k (by omega)) hN
            obtain ⟨hsy, hsw⟩ := star_spec n ha m (k := k) hNy
            rw [hN'eq, wt_succ_of_lt n ha m hsy, hsw]
            have h5 := H5 k (by omega)
            have e : (a k : ℤ) * m k = m k + ((a k : ℤ) - 1) * m k := by ring
            linarith
          · rw [wt_succ_of_lt n ha m (hTk N' hN'T)]
            exact H4 k (by omega) N' hN'T hcN'
  -- conclusion (3.10): Inv-b(s) would make `g_{s+1}` non-positive
  intro k hk
  rcases inv s le_rfl with hpos | ⟨N, hN, hgap, hwt⟩
  · rcases Nat.lt_or_ge k (s + 1) with h | h
    · exact hpos k (by omega)
    · have : k = s + 1 := by omega
      subst this
      exact H7
  · exfalso
    obtain ⟨hTs, hrec⟩ := H2 s le_rfl
    obtain ⟨N', hN', -, -⟩ := step_neg n ha m G s (T s) (c s) H1 hTs hrec (H3 s le_rfl)
      (H6 s le_rfl) N hN hwt hgap
    have h1 := H7 N' (Finsupp.mem_support_iff.mpr hN'.2.1)
    have h2 := hN'.1
    omega

end AMS
