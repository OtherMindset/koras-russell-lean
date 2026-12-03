-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, AMS formalization, session 4, file 2. Written by Claude Sonnet 5.5: B12, the representation (g ≠ 0).
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Adjoin.Basic
import KorasRussell.AMS.Core1
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Lring
import KorasRussell.AMS.RepShape
import KorasRussell.AMS.Bridge
import KorasRussell.AMS.RepPos
import KorasRussell.AMS.L456

/-!
# B12: every nonzero element of `K[f, g]` has a standard degree (`g ≠ 0`)

`AMS.stdRepAt_of_ne_zero`: for `0 < deg f` and `g ≠ 0`, with `m_k = deg ε(g_k)` from Lemma 5/6
(`AMS.lemma56`), `N = s + 1`: `StdRepAt K f g N m`. Route: `h = H(f, g)`, reduce `H` modulo the monic `P`
(`ε P = 0`), expand the remainder in the positive standard monomials, group by `y`-degree, and apply
`AMS.isStdDeg_of_representation`.
-/

open Polynomial AddMonoidAlgebra

namespace AMS

variable {K : Type*} [Field K]

/-- `H(f, g)` for `H ∈ K[x][y]`. -/
noncomputable def phiFG (f g : K[X]) : K[X][X] →+* K[X] :=
  Polynomial.eval₂RingHom (Polynomial.aeval f).toRingHom g

theorem eps_embL_phi (f g : K[X]) (hf : f ≠ 0) (H : K[X][X]) :
    eps f g hf (embL H) = algebraMap K[X] (RatFunc K) (phiFG f g H) := by
  unfold eps
  rw [evalL_embL]
  unfold phiFG
  rw [Polynomial.coe_eval₂RingHom,
    Polynomial.hom_eval₂ H (Polynomial.aeval f).toRingHom (algebraMap K[X] (RatFunc K))]
  congr 1
  refine RingHom.ext fun p => ?_
  simp [Polynomial.aeval_algebraMap_apply]

theorem exists_phi_of_mem_adjoin (f g h : K[X]) (hh : h ∈ Algebra.adjoin K ({f, g} : Set K[X])) :
    ∃ H : K[X][X], phiFG f g H = h := by
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [phiFG]⟩
    · have : x = g := by simpa using hx
      subst this
      exact ⟨X, by simp [phiFG]⟩
  | algebraMap r => exact ⟨C (C r), by simp [phiFG]⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, rfl⟩ := hx
    obtain ⟨B, rfl⟩ := hy
    exact ⟨A + B, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A, rfl⟩ := hx
    obtain ⟨B, rfl⟩ := hy
    exact ⟨A * B, map_mul _ _ _⟩

/-- A polynomial in `K[x][y]` whose image in `L` is monic in `y` of degree `D` is monic of degree `D`. -/
theorem monic_of_monicY {Q : K[X][X]} {D : ℕ} (hQ : MonicY D (embL Q : LR K)) :
    Q.Monic ∧ Q.natDegree = D := by
  have hhigh : ∀ j, D < j → Q.coeff j = 0 := by
    intro j hj
    ext i
    by_contra hne
    have h1 : (embL Q : LR K).coeff (mon j i) ≠ 0 := by
      rw [coeff_embL, if_pos (Int.natCast_nonneg i)]
      simpa using hne
    have := hQ.1 (mon j i) (Finsupp.mem_support_iff.mpr h1)
    simp at this
    omega
  have htop : Q.coeff D = 1 := by
    ext i
    have h1 := hQ.2 (i : ℤ)
    rw [coeff_embL, if_pos (Int.natCast_nonneg i)] at h1
    rw [Polynomial.coeff_one]
    by_cases hi : i = 0
    · subst hi
      simpa using h1
    · rw [if_neg hi]
      have : ((i : ℤ) = 0) = False := by simpa using hi
      rw [if_neg (by simpa using hi)] at h1
      simpa using h1
  have hdeg : Q.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhigh) (by rw [htop]; exact one_ne_zero)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

theorem eps_xpowL_nat (f g : K[X]) (hf : f ≠ 0) (i : ℤ) :
    eps f g hf (xpowL i) = algebraMap K[X] (RatFunc K) f ^ i := by
  unfold eps xpowL
  rw [evalL_single]
  simp

theorem gcdSeq_eq_dZ (n : ℕ) (m : ℕ → ℤ) (s : ℕ) (hm : ∀ k ≤ s, 0 ≤ m k) :
    ∀ k ≤ s + 1, gcdSeq n (fun k => (m k).toNat) k = dZ n m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [gcdSeq_succ, dZ_succ, ih (by omega)]
    have := hm k (by omega)
    congr 1
    omega

theorem eps_stdMon_poly (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) (a : ℕ → ℕ) (k : ℕ) (u : Mon)
    (hG : ∀ l ≤ k, eps f g hf (G l) ≠ 0) (c : K) (hx : 0 ≤ xe u) :
    eps f g hf (c • stdMon G a k u) =
      algebraMap K[X] (RatFunc K) ((C c * X ^ (xe u).toNat).comp f) *
        eps f g hf (stdProd G a k (yd u)) := by
  have h1 : eps f g hf (stdMon G a k u) =
      algebraMap K[X] (RatFunc K) f ^ (xe u).toNat * eps f g hf (stdProd G a k (yd u)) := by
    unfold stdMon
    rw [map_mul, eps_xpowL_nat, ← zpow_natCast, Int.toNat_of_nonneg hx]
  rw [map_smul, h1, Algebra.smul_def]
  simp [Polynomial.mul_comp, mul_assoc]

/-- **B12 (`g ≠ 0`).** Every nonzero element of `K[f, g]` has a standard degree. -/
theorem stdRepAt_of_ne_zero [CharZero K] (f g : K[X]) (hn : 0 < f.natDegree) (hg : g ≠ 0) :
    ∃ (N : ℕ) (m : ℕ → ℕ), 0 < N ∧ m 0 = g.natDegree ∧ StdRepAt K f g N m := by
  have hf : f ≠ 0 := fun h => by simp [h] at hn
  obtain ⟨s, S, T, c, hT, heps, hPP, hPM, hG⟩ := lemma56 f g hf hn hg
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  have hm : ∀ k ≤ s, 0 ≤ S.m k := fun k hk =>
    intDegree_eps_nonneg_of_isPoly f g hf (hG k hk).1
  have hne : ∀ k ≤ s, eps f g hf (S.G k) ≠ 0 := S.eps_ne_zero
  have hDpos : 0 < Dr S.a (s + 1) := Dr_pos ha _
  refine ⟨s + 1, fun k => (S.m k).toNat, Nat.succ_pos _, ?_, ?_⟩
  · have h0 : S.m 0 = g.natDegree := by
      show RatFunc.intDegree (eps f g hf (S.G 0)) = _
      rw [S.G_zero]
      unfold eps yL
      rw [evalL_y, RatFunc.intDegree_polynomial]
    show (S.m 0).toNat = _
    omega
  intro h hh hh0
  obtain ⟨H0, rfl⟩ := exists_phi_of_mem_adjoin f g h hh
  obtain ⟨P', hP'⟩ := exists_embL_of_isPoly hPP
  have hmon' : MonicY (Dr S.a (s + 1)) (embL P' : LR K) := by rw [hP']; exact hPM
  obtain ⟨hPmonic, hPdeg⟩ := monic_of_monicY hmon'
  have hP1 : P' ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hPdeg
    omega
  have hphiP : phiFG f g P' = 0 := by
    have := eps_embL_phi f g hf P'
    rw [hP'] at this
    have h2 : algebraMap K[X] (RatFunc K) (phiFG f g P') = 0 := by rw [← this]; exact heps
    exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h2
  set R := H0 %ₘ P' with hR
  have hdecomp : phiFG f g H0 = phiFG f g R := by
    have := Polynomial.modByMonic_add_div H0 P'
    conv_lhs => rw [← this]
    rw [map_add, map_mul, hphiP, zero_mul, add_zero]
  have hRdeg : R.natDegree < Dr S.a (s + 1) := by
    rw [← hPdeg]; exact Polynomial.natDegree_modByMonic_lt H0 hPmonic hP1
  have hRsupp : ∀ w ∈ (embL R : LR K).coeff.support, yd w < Dr S.a (s + 1) := by
    intro w hw
    have h1 := Finsupp.mem_support_iff.mp hw
    rw [eq_mon_of_yd (rfl : yd w = yd w), coeff_embL] at h1
    by_contra hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (n := yd w) (by omega)] at h1
    simp at h1
  obtain ⟨T', c', hT', hpos', hrep⟩ := exists_stdComb_pos ha (fun l hl => (hG l hl).2)
    (fun l hl => (hG l hl).1) (le_refl _) (isPoly_embL R) hRsupp
  -- the polynomial coefficients
  classical
  set Cp : ℕ → K[X] := fun t =>
    ∑ u ∈ T'.filter (fun u => yd u = t), C (c' u) * X ^ (xe u).toNat with hCp
  set M : ℕ → RatFunc K := fun t => eps f g hf (stdProd S.G S.a s t) with hMdef
  have hsum_all : algebraMap K[X] (RatFunc K) (phiFG f g H0) =
      ∑ t ∈ Finset.range (Dr S.a (s + 1)),
        algebraMap K[X] (RatFunc K) ((Cp t).comp f) * M t := by
    rw [hdecomp, ← eps_embL_phi f g hf R, hrep]
    unfold stdComb
    rw [map_sum]
    have hterm : ∀ u ∈ T', eps f g hf (c' u • stdMon S.G S.a s u) =
        algebraMap K[X] (RatFunc K) ((C (c' u) * X ^ (xe u).toNat).comp f) * M (yd u) := by
      intro u hu
      by_cases hc : c' u = 0
      · simp [hc]
      · exact eps_stdMon_poly f g hf S.G S.a s u hne (c' u) (hpos' u hu hc)
    rw [Finset.sum_congr rfl hterm,
      ← Finset.sum_fiberwise_of_maps_to (g := yd) (t := Finset.range (Dr S.a (s + 1)))
        (fun u hu => Finset.mem_range.mpr (hT' u hu))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hCp]
    simp only [Polynomial.sum_comp, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2]
  set sidx := (Finset.range (Dr S.a (s + 1))).filter (fun t => Cp t ≠ 0) with hsidx
  have hmem : ∀ t ∈ sidx, t < Dr S.a (s + 1) ∧ Cp t ≠ 0 := fun t ht => by
    rw [hsidx, Finset.mem_filter, Finset.mem_range] at ht
    exact ht
  have hsum : algebraMap K[X] (RatFunc K) (phiFG f g H0) =
      ∑ t ∈ sidx, algebraMap K[X] (RatFunc K) ((Cp t).comp f) * M t := by
    rw [hsum_all, hsidx, Finset.sum_filter_of_ne]
    intro t _ hne' hCp0
    apply hne'
    rw [hCp0]
    simp
  have hs : sidx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    exact hh0 ((map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp hsum)
  have hx0 : (xpowL 0 : LR K) = 1 := by
    unfold xpowL
    rw [AddMonoidAlgebra.one_def, mon_zero]
  have hstdMon0 : ∀ t, stdMon S.G S.a s (mon t 0) = stdProd S.G S.a s t := by
    intro t
    unfold stdMon
    rw [xe_mon, hx0, one_mul, yd_mon]
  have hM : ∀ t ∈ sidx, M t ≠ 0 := by
    intro t _
    have := (eps_stdMon f g hf S.G S.a s (mon t 0) hne).1
    rwa [hstdMon0] at this
  have hdeg : ∀ t ∈ sidx, RatFunc.intDegree (M t) =
      ∑ k ∈ Finset.range (s + 1), (digit S.a k t : ℤ) * (((S.m k).toNat : ℕ) : ℤ) := by
    intro t _
    have := (eps_stdMon f g hf S.G S.a s (mon t 0) hne).2
    rw [hstdMon0] at this
    rw [show RatFunc.intDegree (M t) = _ from this]
    unfold wt
    simp only [xe_mon, yd_mon, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 := hm k (by have := Finset.mem_range.mp hk; omega)
    show (digit S.a k t : ℤ) * S.m k = _
    rw [Int.toNat_of_nonneg h1]
  have haS : ∀ k < s + 1, aSeq f.natDegree (fun k => (S.m k).toNat) k = S.a k := by
    intro k hk
    unfold aSeq
    rw [gcdSeq_eq_dZ _ _ s hm k (by omega), gcdSeq_eq_dZ _ _ s hm (k + 1) (by omega)]
    rfl
  have hstd : ∀ t ∈ sidx, ∀ k < s + 1, digit S.a k t <
      aSeq f.natDegree (fun k => (S.m k).toNat) k := by
    intro t _ k hk
    rw [haS k hk]
    exact digit_lt ha k t
  have hinj : ∀ t ∈ sidx, ∀ t' ∈ sidx, (∀ k < s + 1, digit S.a k t = digit S.a k t') → t = t' := by
    intro t ht t' ht' hd
    have e1 := sum_digit_mul_Dr ha (k := s) (hmem t ht).1
    have e2 := sum_digit_mul_Dr ha (k := s) (hmem t' ht').1
    rw [← e1, ← e2]
    exact Finset.sum_congr rfl fun k hk => by rw [hd k (Finset.mem_range.mp hk)]
  have := isStdDeg_of_representation f (phiFG f g H0) hn (fun k => (S.m k).toNat) (s + 1) sidx hs
    Cp M (fun t k => digit S.a k t) (fun t ht => (hmem t ht).2) hM hdeg hstd hinj hsum
  exact this.2

end AMS
