-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 5: the K(x)-basis of K(z) and Lemma 4, case B.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Ez
import KorasRussell.AMS.Indep
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps

/-!
# The basis `z^j b_t` of `K(z)` over `K(x)`, and Makar-Limanov's Lemma 4, case (B)

* `basis_span`, `basis_indep` (2.1): the `n = d_s D_{s+1}` elements `z^j b_t` are a `K(x)`-basis of `K(z)`.
* `natDegree_relation_ge` (2.8 B-i): a monic relation has `y`-degree `≥ D_{s+1}`.
* `lemma4_caseB` (2.9): if the minimal relation `Q` has `y`-degree `D_{s+1}`, then `g_s ^ a_s - Q` expands in
  `s`-standard monomials inside the upper window.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem MLSeq.monicY_G {f g : K[X]} {hf : f ≠ 0} {s : ℕ} (hn : 0 < f.natDegree) (S : MLSeq f g hf s) :
    ∀ k ≤ s, MonicY (Dr S.a k) (S.G k) := by
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  rcases s with _ | s'
  · intro k hk
    have : k = 0 := by omega
    subst this
    rw [Dr_zero, S.G_zero]
    exact monicY_yL
  · exact monicY_of_rec ha S.G S.T S.c s' S.G_zero
      (fun k hk => ⟨S.T_lt k (by omega), S.G_succ k (by omega)⟩)

theorem monicY_sub_monicY_lt {D : ℕ} {p q : LR K} (hp : MonicY D p) (hq : MonicY D q) :
    ∀ w ∈ (p - q).coeff.support, yd w < D := by
  intro w hw
  have hne := Finsupp.mem_support_iff.mp hw
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hne
  by_contra hlt
  have hle : yd w = D := by
    by_contra hh
    have h1 : p.coeff w = 0 := by
      by_contra h2
      have := hp.1 w (Finsupp.mem_support_iff.mpr h2)
      omega
    have h2 : q.coeff w = 0 := by
      by_contra h2
      have := hq.1 w (Finsupp.mem_support_iff.mpr h2)
      omega
    exact hne (by rw [h1, h2, sub_zero])
  rw [eq_mon_of_yd hle, hp.2, hq.2] at hne
  simp at hne

section Eps

variable {f g : K[X]} {hf : f ≠ 0} {s : ℕ} (S : MLSeq f g hf s)

/-- `b_t = ε(P_s(t)) ≠ 0` and `deg b_t = wt_s(t, 0)`. -/
theorem MLSeq.b_spec (t : ℕ) :
    S.b t ≠ 0 ∧ RatFunc.intDegree (S.b t) = S.w s (mon t 0) := by
  have h1 : xpowL (0 : ℤ) = (1 : LR K) := by
    unfold xpowL
    rw [AddMonoidAlgebra.one_def, ← mon_zero]
  have h2 : stdMon S.G S.a s (mon t 0) = stdProd S.G S.a s t := by
    unfold stdMon
    simp [h1]
  have := eps_stdMon f g hf S.G S.a s (mon t 0) (fun l hl => S.eps_ne_zero l hl)
  rw [h2] at this
  exact this

/-- The sum `ε(∑ c_u S_s(u))` has no cancellation: its degree is the largest `wt_s(u)` among `c_u ≠ 0`. -/
theorem eps_stdComb (hn : 0 < f.natDegree) (T : Finset Mon) (c : Mon → K)
    (hT : ∀ u ∈ T, yd u < Dr S.a (s + 1)) (hne : ∃ u ∈ T, c u ≠ 0) :
    eps f g hf (stdComb S.G S.a s T c) ≠ 0 ∧
      (∃ u ∈ T, c u ≠ 0 ∧
        RatFunc.intDegree (eps f g hf (stdComb S.G S.a s T c)) = S.w s u) ∧
      ∀ u ∈ T, c u ≠ 0 → S.w s u ≤ RatFunc.intDegree (eps f g hf (stdComb S.G S.a s T c)) := by
  classical
  set T' := T.filter (fun u => c u ≠ 0) with hT'
  have hT'mem : ∀ u, u ∈ T' ↔ u ∈ T ∧ c u ≠ 0 := fun u => by rw [hT', Finset.mem_filter]
  have hT'ne : T'.Nonempty := by
    obtain ⟨u, hu, hcu⟩ := hne
    exact ⟨u, (hT'mem u).mpr ⟨hu, hcu⟩⟩
  have hsum : stdComb S.G S.a s T c = ∑ u ∈ T', c u • stdMon S.G S.a s u := by
    unfold stdComb
    rw [hT', Finset.sum_filter_of_ne]
    intro u _ h0 hc
    apply h0
    rw [hc, zero_smul]
  set b : Mon → RatFunc K := fun u => algebraMap K (RatFunc K) (c u) * eps f g hf (stdMon S.G S.a s u)
    with hb
  have hε : eps f g hf (stdComb S.G S.a s T c) = ∑ u ∈ T', b u := by
    rw [hsum, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [map_smul, Algebra.smul_def]
  have hspec : ∀ u ∈ T', eps f g hf (stdMon S.G S.a s u) ≠ 0 ∧
      RatFunc.intDegree (eps f g hf (stdMon S.G S.a s u)) = S.w s u := fun u _ =>
    eps_stdMon f g hf S.G S.a s u (fun l hl => S.eps_ne_zero l hl)
  have hbne : ∀ u ∈ T', b u ≠ 0 := by
    intro u hu
    have hcu := ((hT'mem u).mp hu).2
    refine mul_ne_zero ?_ (hspec u hu).1
    rw [RatFunc.algebraMap_eq_C]
    intro h0
    exact hcu (by simpa using h0)
  have hbdeg : ∀ u ∈ T', RatFunc.intDegree (b u) = S.w s u := by
    intro u hu
    have hcu := ((hT'mem u).mp hu).2
    have h1 : algebraMap K (RatFunc K) (c u) ≠ 0 := by
      rw [RatFunc.algebraMap_eq_C]
      intro h0
      exact hcu (by simpa using h0)
    rw [hb]
    simp only
    rw [RatFunc.intDegree_mul h1 (hspec u hu).1, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C,
      zero_add, (hspec u hu).2]
  have hinj : Set.InjOn (fun u => RatFunc.intDegree (b u)) (T' : Set Mon) := by
    intro u hu v hv huv
    have hu' := (hT'mem u).mp hu
    have hv' := (hT'mem v).mp hv
    simp only at huv
    rw [hbdeg u hu, hbdeg v hv] at huv
    exact wt_injective hn S.m s (hT u hu'.1) (hT v hv'.1) huv
  obtain ⟨u0, hu0, hne0, hdeg, hmax⟩ := exists_intDegree_sum T' hT'ne b hbne hinj
  rw [← hε] at hne0 hdeg
  refine ⟨hne0, ⟨u0, ((hT'mem u0).mp hu0).1, ((hT'mem u0).mp hu0).2, ?_⟩, ?_⟩
  · rw [hdeg, hbdeg u0 hu0]
  · intro u hu hcu
    have hu1 : u ∈ T' := (hT'mem u).mpr ⟨hu, hcu⟩
    have := hmax u hu1
    rw [hbdeg u hu1] at this
    rw [hdeg]
    exact this

end Eps

/-- Forget nothing: a rational function as an element of `Ez K f`. -/
def ofRF {f : K[X]} (x : RatFunc K) : Ez K f := x

section Basis

variable (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)

theorem sum_family (β : ℕ → ℕ → RatFunc K) (d D : ℕ) :
    ∑ p : Fin d × Fin D, AMS.substF f hn (β p.1 p.2) * (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) =
      ∑ j ∈ Finset.range d, ∑ t ∈ Finset.range D,
        AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) := by
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ t ∈ Finset.range D,
    AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t)) d]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range (fun t => AMS.substF f hn (β j t) * (RatFunc.X ^ (j : ℕ) * S.b t)) D]

include hn in
theorem basis_linIndep :
    haveI : Fact (0 < f.natDegree) := ⟨hn⟩
    LinearIndependent (RatFunc K) (fun p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)) =>
      (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) := by
  haveI : Fact (0 < f.natDegree) := ⟨hn⟩
  apply linearIndependent_of_intDegree_emod
  · intro p
    have h1 := (S.b_spec p.2.1).1
    show (RatFunc.X ^ (p.1 : ℕ) * S.b p.2 : RatFunc K) ≠ 0
    exact mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) h1
  · intro p q hpq heq
    have hdeg : ∀ r : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
        RatFunc.intDegree (toRF (ofRF (RatFunc.X ^ (r.1 : ℕ) * S.b r.2) : Ez K f)) =
          (r.1 : ℤ) + S.w s (mon r.2 0) := by
      intro r
      have hb := S.b_spec r.2
      show RatFunc.intDegree (RatFunc.X ^ (r.1 : ℕ) * S.b r.2) = _
      rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hb.1, hb.2]
      have := RatFunc.intDegree_X (K := K)
      have h2 := (intDegree_pow_aux (RatFunc.X_ne_zero (K := K)) r.1).2
      rw [h2, this]
      ring
    rw [hdeg p, hdeg q] at heq
    have := basis_residues hn S.m s p.1.2 q.1.2 p.2.2 q.2.2 heq
    apply hpq
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

include hn in
/-- 2.1, spanning: every `e ∈ K(z)` is `∑_{j < d_s} ∑_{t < D_{s+1}} σ(β_{j,t}) z^j b_t`
(B3 = `AMS.linearIndependent_of_intDegree_emod`, 1.7, B4 = `AMS.finrank_Ez`, 1.1(c)). -/
theorem basis_span (e : RatFunc K) :
    ∃ β : ℕ → ℕ → RatFunc K, e = ∑ j ∈ Finset.range (S.d (s + 1)),
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) := by
  haveI : Fact (0 < f.natDegree) := ⟨hn⟩
  have hli := basis_linIndep f g hf hn S
  have hcard : Fintype.card (Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1))) =
      Module.finrank (RatFunc K) (Ez K f) := by
    rw [finrank_Ez, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Dr_mul_dZ hn S.m s
    rw [mul_comm]
    exact this
  haveI : FiniteDimensional (RatFunc K) (Ez K f) :=
    Module.finite_of_finrank_pos (by rw [finrank_Ez]; exact hn)
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hmem : (ofRF e : Ez K f) ∈ Submodule.span (RatFunc K) (Set.range (fun p :
      Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)) =>
        (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f))) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc K)).mp hmem
  set β : ℕ → ℕ → RatFunc K := fun j t =>
    if h : j < S.d (s + 1) ∧ t < Dr S.a (s + 1) then c (⟨j, h.1⟩, ⟨t, h.2⟩) else 0 with hβ
  refine ⟨β, ?_⟩
  rw [← sum_family f g hf hn S β (S.d (s + 1)) (Dr S.a (s + 1))]
  have key : ∀ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
      toRF (c p • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) =
        AMS.substF f hn (β p.1 p.2) * (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) := by
    intro p
    have hp : (p.1 : ℕ) < S.d (s + 1) ∧ (p.2 : ℕ) < Dr S.a (s + 1) := ⟨p.1.2, p.2.2⟩
    have hβp : β p.1 p.2 = c p := by
      rw [hβ]
      simp only
      rw [dif_pos hp]
    rw [smul_Ez_eq f (c p), hβp]
    rfl
  calc e = toRF (ofRF e : Ez K f) := rfl
    _ = toRF (∑ p, c p • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) := by rw [hc]
    _ = ∑ p, toRF (c p • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) := rfl
    _ = _ := Finset.sum_congr rfl (fun p _ => key p)

include hn in
/-- 2.1, independence (in particular of the `b_t`, `j = 0`). -/
theorem basis_indep (β : ℕ → ℕ → RatFunc K)
    (h0 : ∑ j ∈ Finset.range (S.d (s + 1)),
      ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) = 0) :
    ∀ j < S.d (s + 1), ∀ t < Dr S.a (s + 1), β j t = 0 := by
  haveI : Fact (0 < f.natDegree) := ⟨hn⟩
  have hli := basis_linIndep f g hf hn S
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
      β p.1 p.2 • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f) = 0 := by
    have h1 := sum_family f g hf hn S β (S.d (s + 1)) (Dr S.a (s + 1))
    rw [h0] at h1
    show toRF (∑ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
      β p.1 p.2 • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) = 0
    have : toRF (∑ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
        β p.1 p.2 • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) =
        ∑ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
          AMS.substF f hn (β p.1 p.2) * (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) := by
      show ∑ p : Fin (S.d (s + 1)) × Fin (Dr S.a (s + 1)),
        toRF (β p.1 p.2 • (ofRF (RatFunc.X ^ (p.1 : ℕ) * S.b p.2) : Ez K f)) = _
      apply Finset.sum_congr rfl
      intro p _
      rw [smul_Ez_eq f (β p.1 p.2)]
      rfl
    rw [this, h1]
  intro j hj t ht
  exact hli (fun p => β p.1 p.2) hsum (⟨j, hj⟩, ⟨t, ht⟩)

end Basis

section CaseB

variable (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)

include hn in
/-- 2.8 (B-i): a monic relation `Q` (from B5) has `y`-degree `≥ D_{s+1}`, because the `b_t` are
independent. -/
theorem natDegree_relation_ge (Q : K[X][X]) (hQ : Q.Monic) (hQ0 : eps f g hf (embL Q) = 0) :
    Dr S.a (s + 1) ≤ Q.natDegree := by
  by_contra hlt
  push_neg at hlt
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  have hmon := S.monicY_G hn
  have hQm := monicY_embL hQ
  obtain ⟨T, c, hT, hrep⟩ := exists_stdComb ha hmon (D := Q.natDegree + 1) (by omega)
    (h := embL Q) (fun w hw => by have := hQm.1 w hw; omega)
  have hne : ∃ u ∈ T, c u ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hQm.ne_zero
    rw [hrep]
    unfold stdComb
    apply Finset.sum_eq_zero
    intro u hu
    rw [hcon u hu, zero_smul]
  have := (eps_stdComb S hn T c (fun u hu => by have := hT u hu; omega) hne).1
  rw [← hrep] at this
  exact this hQ0

include hn in
/-- 2.9 (B-iii), **case (B)**: if the minimal relation has `y`-degree `D_{s+1}`, then
`g_s^{a_s} - Q` expands in `s`-standard monomials and `P = Q ∈ K[x][y]`. -/
theorem lemma4_caseB (Q : K[X][X]) (hQ : Q.Monic) (hQ0 : eps f g hf (embL Q) = 0)
    (hdeg : Q.natDegree = Dr S.a (s + 1)) :
    ∃ (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      S.next T c = embL Q := by
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  have hmon := S.monicY_G hn
  have hGa : MonicY (Dr S.a (s + 1)) (S.G s ^ S.a s) := by
    rw [Dr_succ]
    exact monicY_pow (hmon s le_rfl) _
  have hQm : MonicY (Dr S.a (s + 1)) (embL Q) := by
    rw [← hdeg]
    exact monicY_embL hQ
  obtain ⟨T, c, hT, hrep⟩ := exists_stdComb ha hmon (D := Dr S.a (s + 1)) le_rfl
    (h := S.G s ^ S.a s - embL Q) (monicY_sub_monicY_lt hGa hQm)
  have hnext : S.next T c = embL Q := by
    unfold MLSeq.next
    rw [← hrep, sub_sub_cancel]
  refine ⟨T, c, hT, ?_, hnext⟩
  intro u hu hcu
  have hε : eps f g hf (stdComb S.G S.a s T c) = eps f g hf (S.G s) ^ S.a s := by
    rw [← hrep, map_sub, hQ0, sub_zero, map_pow]
  obtain ⟨_, _, hmax⟩ := eps_stdComb S hn T c hT ⟨u, hu, hcu⟩
  have h1 := hmax u hu hcu
  rw [hε, (intDegree_pow_aux (S.eps_ne_zero s le_rfl) (S.a s)).2] at h1
  exact h1

end CaseB

end AMS
