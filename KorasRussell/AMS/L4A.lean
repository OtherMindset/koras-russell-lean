-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, Opus file 3: Lemma 4, case (A).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Trunc
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps
import KorasRussell.AMS.Lem4

/-!
# Makar-Limanov's Lemma 4, case (A) (PROOF_L4_L6.md, 2.3–2.7)

`ε(g_s)^{a_s} = ∑_{j < d_s} ∑_{t < D_{s+1}} σ(β_{j,t}) z^j b_t` with `A_1 := ∑_{j ≥ 1} … ≠ 0`. The terms have
pairwise distinct degrees `n·deg β_{j,t} + j + wt_s(t, 0)` (distinct mod `n`), so every term has degree
`≤ a_s m_s`, and `D := deg A_1 ≢ 0 (mod d_s)`. Truncating each `β_{0,t}` (B8, `exists_trunc`) at
`E_t = ⌊(D - wt_s(t,0))/n⌋ + 1` gives `r_s`, and `P = g_s^{a_s} - r_s` has `ε(P) = A_1 + (terms of degree < D)`.

* `term_spec`, `sum_terms_spec`: degrees of the terms and of their sums.
* `lemma4_caseA` (statement of AMS_Plan2, namespace `AMS`; it is the hypothesis `hA` of `lemma4_of_cases`).
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem wt_mon_eq (n : ℕ) (a : ℕ → ℕ) (m : ℕ → ℤ) (k t : ℕ) (i : ℤ) :
    wt n a m k (mon t i) = (n : ℤ) * i + wt n a m k (mon t 0) := by
  unfold wt
  simp

section CaseA

variable (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)

/-- The term `σ(φ) z^j b_t` for `φ ≠ 0`: nonzero, of degree `n·deg φ + j + wt_s(t, 0)`. -/
theorem term_spec (φ : RatFunc K) (hφ : φ ≠ 0) (j t : ℕ) :
    AMS.substF f hn φ * (RatFunc.X ^ j * S.b t) ≠ 0 ∧
      RatFunc.intDegree (AMS.substF f hn φ * (RatFunc.X ^ j * S.b t)) =
        (f.natDegree : ℤ) * RatFunc.intDegree φ + ((j : ℤ) + S.w s (mon t 0)) := by
  have h1 : AMS.substF f hn φ ≠ 0 := by
    intro h
    apply hφ
    apply substF_injective f hn
    rw [h, map_zero]
  have hb := S.b_spec t
  have hX := intDegree_pow_aux (RatFunc.X_ne_zero (K := K)) j
  have h2 : RatFunc.X ^ j * S.b t ≠ 0 := mul_ne_zero hX.1 hb.1
  refine ⟨mul_ne_zero h1 h2, ?_⟩
  rw [RatFunc.intDegree_mul h1 h2, RatFunc.intDegree_mul hX.1 hb.1, intDegree_substF f hn φ hφ, hX.2,
    RatFunc.intDegree_X, hb.2]
  ring

/-- A nonzero partial sum `∑_{j ∈ J} ∑_t σ(β_{j,t}) z^j b_t` (`J ⊆ [0, d_s)`) has the degree of one of
its nonzero terms, and every nonzero term has degree at most that (B2 + 1.7). -/
theorem sum_terms_spec (β : ℕ → ℕ → RatFunc K) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < S.d (s + 1))
    (hA : ∑ j ∈ J, ∑ t ∈ Finset.range (Dr S.a (s + 1)),
      AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) ≠ 0) :
    ∃ j₀ ∈ J, ∃ t₀ < Dr S.a (s + 1), β j₀ t₀ ≠ 0 ∧
      RatFunc.intDegree (∑ j ∈ J, ∑ t ∈ Finset.range (Dr S.a (s + 1)),
        AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t)) =
        (f.natDegree : ℤ) * RatFunc.intDegree (β j₀ t₀) + ((j₀ : ℤ) + S.w s (mon t₀ 0)) ∧
      ∀ j ∈ J, ∀ t < Dr S.a (s + 1), β j t ≠ 0 →
        (f.natDegree : ℤ) * RatFunc.intDegree (β j t) + ((j : ℤ) + S.w s (mon t 0)) ≤
          RatFunc.intDegree (∑ j ∈ J, ∑ t ∈ Finset.range (Dr S.a (s + 1)),
            AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t)) := by
  classical
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ × ℕ → RatFunc K,
      ∀ p, τ p = AMS.substF f hn (β p.1 p.2) * (RatFunc.X ^ p.1 * S.b p.2) := ⟨_, fun _ => rfl⟩
  set s' := (J ×ˢ Finset.range (Dr S.a (s + 1))).filter (fun p => β p.1 p.2 ≠ 0) with hs'
  have hmem : ∀ p, p ∈ s' ↔ p.1 ∈ J ∧ p.2 < Dr S.a (s + 1) ∧ β p.1 p.2 ≠ 0 := fun p => by
    rw [hs', Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]
  have hsum : ∑ j ∈ J, ∑ t ∈ Finset.range (Dr S.a (s + 1)),
      AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) = ∑ p ∈ s', τ p := by
    rw [hs', Finset.sum_filter_of_ne, Finset.sum_product]
    · simp only [hτ]
    · intro p _ hp h0
      apply hp
      rw [hτ, h0, map_zero, zero_mul]
  rw [hsum] at hA ⊢
  have hne : s'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hA
    rw [h0, Finset.sum_empty]
  have hdeg : ∀ p ∈ s', τ p ≠ 0 ∧ RatFunc.intDegree (τ p) =
      (f.natDegree : ℤ) * RatFunc.intDegree (β p.1 p.2) + ((p.1 : ℤ) + S.w s (mon p.2 0)) :=
    fun p hp => by
      rw [hτ]
      exact term_spec f g hf hn S _ ((hmem p).mp hp).2.2 p.1 p.2
  have hinj : Set.InjOn (fun p => RatFunc.intDegree (τ p)) (s' : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hp' := (hmem p).mp hp
    have hq' := (hmem q).mp hq
    simp only at hpq
    rw [(hdeg p hp).2, (hdeg q hq).2] at hpq
    have hres : ((p.1 : ℤ) + S.w s (mon p.2 0)) % (f.natDegree : ℤ) =
        ((q.1 : ℤ) + S.w s (mon q.2 0)) % (f.natDegree : ℤ) := by
      have e : (p.1 : ℤ) + S.w s (mon p.2 0) = ((q.1 : ℤ) + S.w s (mon q.2 0)) +
          (f.natDegree : ℤ) * (RatFunc.intDegree (β q.1 q.2) - RatFunc.intDegree (β p.1 p.2)) := by
        linarith
      rw [e, Int.add_mul_emod_self_left]
    have := basis_residues hn S.m s (hJ _ hp'.1) (hJ _ hq'.1) hp'.2.1 hq'.2.1 hres
    exact Prod.ext this.1 this.2
  obtain ⟨p, hp, -, hpdeg, hmax⟩ := exists_intDegree_sum s' hne τ (fun p hp => (hdeg p hp).1) hinj
  have hp' := (hmem p).mp hp
  refine ⟨p.1, hp'.1, p.2, hp'.2.1, hp'.2.2, ?_, ?_⟩
  · rw [hpdeg, (hdeg p hp).2]
  · intro j hj t ht hβ
    have hq : (j, t) ∈ s' := (hmem (j, t)).mpr ⟨hj, ht, hβ⟩
    have := hmax (j, t) hq
    rw [(hdeg (j, t) hq).2] at this
    rw [hpdeg]
    exact this

/-- 2.5–2.7, **case (A)**: `A_1 ≠ 0`; truncation (B8) of the `β_{0,t}` gives `r_s`, and
`P = g_s^{a_s} - r_s` is the next element of the sequence. -/
theorem lemma4_caseA (β : ℕ → ℕ → RatFunc K)
    (hβ : eps f g hf (S.G s) ^ S.a s = ∑ j ∈ Finset.range (S.d (s + 1)),
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t))
    (hA1 : ∑ j ∈ (Finset.range (S.d (s + 1))).erase 0,
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) ≠ 0) :
    ∃ (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      eps f g hf (S.next T c) ≠ 0 ∧
      ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
      RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
      ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u := by
  classical
  have hn' : (0 : ℤ) < f.natDegree := by exact_mod_cast hn
  have hd0 : 0 < S.d (s + 1) := dZ_pos hn _ _
  have hdn : (S.d (s + 1) : ℤ) ∣ (f.natDegree : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dZ_dvd_n _ _ _)
  have hdμ : ∀ t, (S.d (s + 1) : ℤ) ∣ S.w s (mon t 0) := fun t => dZ_dvd_wt _ _ _ _
  have hdam : (S.d (s + 1) : ℤ) ∣ (S.a s : ℤ) * S.m s :=
    (Int.natCast_dvd_natCast.mpr (dZ_succ_dvd _ _ s)).trans (dZ_dvd_aZ_mul hn _ s)
  have hwm : ∀ t (i : ℤ), S.w s (mon t i) = (f.natDegree : ℤ) * i + S.w s (mon t 0) :=
    fun t i => wt_mon_eq _ _ _ _ _ _
  have hG := intDegree_pow_aux (S.eps_ne_zero s le_rfl) (S.a s)
  -- (2.3a): every nonzero term has degree `≤ a_s m_s`
  obtain ⟨-, -, -, -, -, -, hup⟩ := sum_terms_spec f g hf hn S β (Finset.range (S.d (s + 1)))
    (fun j hj => Finset.mem_range.mp hj) (by rw [← hβ]; exact hG.1)
  have hW : ∀ j < S.d (s + 1), ∀ t < Dr S.a (s + 1), β j t ≠ 0 →
      (f.natDegree : ℤ) * RatFunc.intDegree (β j t) + ((j : ℤ) + S.w s (mon t 0)) ≤
        (S.a s : ℤ) * S.m s := by
    intro j hj t ht hb
    have := hup j (Finset.mem_range.mpr hj) t ht hb
    rwa [← hβ, hG.2] at this
  -- (2.5): `D = deg A_1`, `d_s ∤ D`, `D < a_s m_s`
  obtain ⟨A₁, hA₁def⟩ : ∃ A, A = ∑ j ∈ (Finset.range (S.d (s + 1))).erase 0,
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) :=
    ⟨_, rfl⟩
  obtain ⟨j₀, hj₀, t₀, ht₀, hβ₀, hD, -⟩ := sum_terms_spec f g hf hn S β
    ((Finset.range (S.d (s + 1))).erase 0)
    (fun j hj => Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) hA1
  rw [← hA₁def] at hA1 hD
  obtain ⟨D, hDdef⟩ : ∃ D, D = RatFunc.intDegree A₁ := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hj₀0 : j₀ ≠ 0 := Finset.ne_of_mem_erase hj₀
  have hj₀d : j₀ < S.d (s + 1) := Finset.mem_range.mp (Finset.mem_of_mem_erase hj₀)
  have hDnd : ¬ (S.d (s + 1) : ℤ) ∣ D := by
    intro h
    have h2 : (S.d (s + 1) : ℤ) ∣ (j₀ : ℤ) := by
      have e : (j₀ : ℤ) = D - (f.natDegree : ℤ) * RatFunc.intDegree (β j₀ t₀) - S.w s (mon t₀ 0) := by
        rw [hD]
        ring
      rw [e]
      exact dvd_sub (dvd_sub h (Dvd.dvd.mul_right hdn _)) (hdμ t₀)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj₀0) (Int.natCast_dvd_natCast.mp h2)
    omega
  have hDle : D ≤ (S.a s : ℤ) * S.m s := by
    rw [hD]
    exact hW j₀ hj₀d t₀ ht₀ hβ₀
  have hDlt : D < (S.a s : ℤ) * S.m s := by
    rcases lt_or_eq_of_le hDle with h | h
    · exact h
    · exact absurd (by rw [h]; exact hdam) hDnd
  -- (2.6): the cut `E_t` and truncation
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℤ, ∀ t, E t = (D - S.w s (mon t 0)) / (f.natDegree : ℤ) + 1 :=
    ⟨_, fun _ => rfl⟩
  have hE1 : ∀ t, D < (f.natDegree : ℤ) * E t + S.w s (mon t 0) := by
    intro t
    have h1 := Int.lt_ediv_add_one_mul_self (D - S.w s (mon t 0)) hn'
    rw [hE]
    linarith [mul_comm ((D - S.w s (mon t 0)) / (f.natDegree : ℤ) + 1) (f.natDegree : ℤ)]
  have hE2 : ∀ t, (f.natDegree : ℤ) * (E t - 1) + S.w s (mon t 0) ≤ D := by
    intro t
    have h1 := Int.ediv_mul_le (D - S.w s (mon t 0)) (ne_of_gt hn')
    rw [hE]
    linarith [mul_comm ((D - S.w s (mon t 0)) / (f.natDegree : ℤ)) (f.natDegree : ℤ)]
  have htr : ∀ t, ∃ (St : Finset ℤ) (ct : ℤ → K),
      (∀ i ∈ St, β 0 t ≠ 0 ∧ E t ≤ i ∧ i ≤ RatFunc.intDegree (β 0 t)) ∧
      (β 0 t - ∑ i ∈ St, RatFunc.C (ct i) * RatFunc.X ^ i = 0 ∨
        RatFunc.intDegree (β 0 t - ∑ i ∈ St, RatFunc.C (ct i) * RatFunc.X ^ i) < E t) := by
    intro t
    by_cases h0 : β 0 t = 0
    · exact ⟨∅, fun _ => 0, by simp, Or.inl (by simp [h0])⟩
    · have hb := Int.self_le_toNat (RatFunc.intDegree (β 0 t) - E t)
      obtain ⟨St, ct, h1, h2⟩ := exists_trunc (E t)
        ((RatFunc.intDegree (β 0 t) - E t).toNat + 1) (β 0 t) (by push_cast; omega)
      exact ⟨St, ct, fun i hi => ⟨h0, h1 i hi⟩, h2⟩
  choose St ct hSt hρ using htr
  -- `T = {(t, i) : t < D_{s+1}, i ∈ S_t}`, `c(t, i) = c_t(i)`
  obtain ⟨T, hT⟩ : ∃ T : Finset Mon,
      T = ((Finset.range (Dr S.a (s + 1))).sigma St).image (fun x => mon x.1 x.2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Mon → K, ∀ u, c u = ct (yd u) (xe u) := ⟨_, fun _ => rfl⟩
  have hTmem : ∀ u ∈ T, ∃ t < Dr S.a (s + 1), ∃ i ∈ St t, u = mon t i := by
    intro u hu
    rw [hT, Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Finset.mem_sigma, Finset.mem_range] at hx
    exact ⟨x.1, hx.1, x.2, hx.2, rfl⟩
  -- `ε(r_s) = ∑_t σ(ℓ_t) b_t`
  have hεr : eps f g hf (stdComb S.G S.a s T c) = ∑ t ∈ Finset.range (Dr S.a (s + 1)),
      AMS.substF f hn (∑ i ∈ St t, RatFunc.C (ct t i) * RatFunc.X ^ i) * S.b t := by
    have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℤ) => mon x.1 x.2)
        ↑((Finset.range (Dr S.a (s + 1))).sigma St) := by
      intro x _ y _ hxy
      have h1 := congrArg yd hxy
      have h2 := congrArg xe hxy
      simp only [yd_mon, xe_mon] at h1 h2
      exact Sigma.ext h1 (heq_of_eq h2)
    unfold stdComb
    rw [hT, Finset.sum_image hinj, Finset.sum_sigma, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, hc, yd_mon, xe_mon]
    unfold stdMon
    rw [map_mul, eps_xpowL f g hf hn, yd_mon, xe_mon, map_mul, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes]
    ring
  -- `ε(g_s)^{a_s} = ∑_t σ(β_{0,t}) b_t + A_1`, so `ε(P) = A_1 + ∑_t σ(ρ_t) b_t`
  have hsplit : eps f g hf (S.G s) ^ S.a s =
      (∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β 0 t) * S.b t) + A₁ := by
    rw [hβ, hA₁def, ← Finset.add_sum_erase (Finset.range (S.d (s + 1))) _ (Finset.mem_range.mpr hd0)]
    simp only [pow_zero, one_mul]
  obtain ⟨Rs, hRs⟩ : ∃ R, R = ∑ t ∈ Finset.range (Dr S.a (s + 1)),
      AMS.substF f hn (β 0 t - ∑ i ∈ St t, RatFunc.C (ct t i) * RatFunc.X ^ i) * S.b t := ⟨_, rfl⟩
  have hεP : eps f g hf (S.next T c) = A₁ + Rs := by
    unfold MLSeq.next
    rw [map_sub, map_pow, hεr, hsplit, hRs]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  -- (2.7): every nonzero `σ(ρ_t) b_t` has degree `< D`
  have hRlt : Rs = 0 ∨ RatFunc.intDegree Rs < D := by
    rw [hRs]
    refine sum_eq_zero_or_intDegree_lt _ _ _ (fun t _ hne => ?_)
    set ρ := β 0 t - ∑ i ∈ St t, RatFunc.C (ct t i) * RatFunc.X ^ i with hρdef
    have hρ0 : ρ ≠ 0 := by
      intro h0
      apply hne
      rw [h0, map_zero, zero_mul]
    have hρlt : RatFunc.intDegree ρ < E t := by
      rcases hρ t with h | h
      · exact absurd h hρ0
      · exact h
    have hb := S.b_spec t
    have hσ0 : AMS.substF f hn ρ ≠ 0 := by
      intro h
      apply hρ0
      apply substF_injective f hn
      rw [h, map_zero]
    rw [RatFunc.intDegree_mul hσ0 hb.1, intDegree_substF f hn ρ hρ0, hb.2]
    have h2 := hE2 t
    have h3 : (f.natDegree : ℤ) * RatFunc.intDegree ρ ≤ (f.natDegree : ℤ) * (E t - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hn'.le
    have hle : (f.natDegree : ℤ) * RatFunc.intDegree ρ + S.w s (mon t 0) ≤ D := by linarith
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hDnd
      rw [← h]
      exact dvd_add (Dvd.dvd.mul_right hdn _) (hdμ t)
  have hP : eps f g hf (S.next T c) ≠ 0 ∧ RatFunc.intDegree (eps f g hf (S.next T c)) = D := by
    rw [hεP]
    by_cases hR0 : Rs = 0
    · rw [hR0, add_zero]
      exact ⟨hA1, hDdef.symm⟩
    · have hlt : RatFunc.intDegree Rs < RatFunc.intDegree A₁ := by
        rcases hRlt with h | h
        · exact absurd h hR0
        · rw [← hDdef]
          exact h
      obtain ⟨h1, h2⟩ := intDegree_add_of_lt hA1 hR0 hlt
      exact ⟨h1, by rw [h2, hDdef]⟩
  refine ⟨T, c, ?_, ?_, hP.1, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, i, _, rfl⟩ := hTmem u hu
    rw [yd_mon]
    exact ht
  · intro u hu _
    obtain ⟨t, ht, i, hi, rfl⟩ := hTmem u hu
    obtain ⟨hβ0, _, hiβ⟩ := hSt t i hi
    have h1 := hW 0 hd0 t ht hβ0
    rw [hwm]
    have h3 : (f.natDegree : ℤ) * i ≤ (f.natDegree : ℤ) * RatFunc.intDegree (β 0 t) :=
      mul_le_mul_of_nonneg_left hiβ hn'.le
    push_cast at h1
    linarith
  · rw [hP.2]
    exact hDnd
  · rw [hP.2]
    exact hDlt
  · intro u hu _
    obtain ⟨t, _, i, hi, rfl⟩ := hTmem u hu
    obtain ⟨_, hEi, _⟩ := hSt t i hi
    rw [hP.2, hwm]
    have h1 := hE1 t
    have h3 : (f.natDegree : ℤ) * E t ≤ (f.natDegree : ℤ) * i :=
      mul_le_mul_of_nonneg_left hEi hn'.le
    linarith

end CaseA

end AMS
