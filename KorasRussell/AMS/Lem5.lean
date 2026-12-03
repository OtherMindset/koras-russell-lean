-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 6: Lemma 4 assembly and Lemma 5 (termination).
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.MinRel
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps
import KorasRussell.AMS.Lem4

/-!
# Lemma 4 from its two halves, and Lemma 5 (the algorithm terminates)

The two hard halves of Lemma 4 (`lemma4_caseA`, `natDegree_relation_le` of AMS_Plan2) are taken as hypotheses:

* `lemma4_of_cases`: Lemma 4 from case (A) and the bound `Q.natDegree ≤ D_{s+1}`.
* `MLSeq.nonempty_zero`, `MLSeq.extend`: the start and the extension step.
* `lemma5_of_lemma4`: Lemma 5, with Lemma 4 as a hypothesis.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

theorem Dr_congr {a a' : ℕ → ℕ} {k : ℕ} (h : ∀ l < k, a l = a' l) : Dr a k = Dr a' k :=
  Finset.prod_congr rfl (fun l hl => h l (Finset.mem_range.mp hl))

theorem digit_congr {a a' : ℕ → ℕ} {l : ℕ} (h : ∀ j ≤ l, a j = a' j) (t : ℕ) :
    digit a l t = digit a' l t := by
  unfold digit
  rw [Dr_congr (fun j hj => h j hj.le), h l le_rfl]

theorem stdComb_congr {G G' : ℕ → LR K} {a a' : ℕ → ℕ} {k : ℕ} (hG : ∀ l ≤ k, G l = G' l)
    (ha : ∀ l ≤ k, a l = a' l) (T : Finset Mon) (c : Mon → K) :
    stdComb G a k T c = stdComb G' a' k T c := by
  unfold stdComb stdMon stdProd
  apply Finset.sum_congr rfl
  intro u _
  have : ∏ l ∈ Finset.range (k + 1), G l ^ digit a l (yd u) =
      ∏ l ∈ Finset.range (k + 1), G' l ^ digit a' l (yd u) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hl' : l ≤ k := by have := Finset.mem_range.mp hl; omega
    rw [hG l hl', digit_congr (fun j hj => ha j (by omega))]
  rw [this]

theorem dZ_congr {n : ℕ} {m m' : ℕ → ℤ} {k : ℕ} (h : ∀ l < k, m l = m' l) :
    dZ n m k = dZ n m' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dZ_succ, dZ_succ, ih (fun l hl => h l (by omega)), h k (by omega)]

theorem aZ_congr {n : ℕ} {m m' : ℕ → ℤ} {k : ℕ} (h : ∀ l ≤ k, m l = m' l) :
    aZ n m k = aZ n m' k := by
  unfold aZ
  rw [dZ_congr (fun l hl => h l (by omega)), dZ_congr (fun l hl => h l (by omega))]

theorem wt_congr {n : ℕ} {a a' : ℕ → ℕ} {m m' : ℕ → ℤ} {k : ℕ} (ha : ∀ l ≤ k, a l = a' l)
    (hm : ∀ l ≤ k, m l = m' l) (u : Mon) : wt n a m k u = wt n a' m' k u := by
  unfold wt
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ k := by have := Finset.mem_range.mp hl; omega
  rw [digit_congr (fun j hj => ha j (by omega)), hm l hl']

section Cases

variable (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)

include hn in
/-- **B9 (Lemma 4)** from its two hard halves: case (A) (`hA`) and the upper bound on the degree of a minimal
relation (`hR`). -/
theorem lemma4_of_cases
    (hA : ∀ (β : ℕ → ℕ → RatFunc K),
      eps f g hf (S.G s) ^ S.a s = ∑ j ∈ Finset.range (S.d (s + 1)),
        ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) →
      ∑ j ∈ (Finset.range (S.d (s + 1))).erase 0,
        ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) ≠ 0 →
      ∃ (T : Finset Mon) (c : Mon → K),
        (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
        (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
        eps f g hf (S.next T c) ≠ 0 ∧
        ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
        RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
        ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u)
    (hR : ∀ (Q : K[X][X]), (∀ H : K[X][X], eps f g hf (embL H) = 0 → Q ∣ H) → ∀ (β : ℕ → RatFunc K),
      eps f g hf (S.G s) ^ S.a s =
        ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β t) * S.b t →
      Q.natDegree ≤ Dr S.a (s + 1)) :
    ∃ (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      ((eps f g hf (S.next T c) ≠ 0 ∧
          ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
          RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
          ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u) ∨
        (eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c))) := by
  obtain ⟨β, hβ⟩ := basis_span f g hf hn S (eps f g hf (S.G s) ^ S.a s)
  by_cases hA1 : ∑ j ∈ (Finset.range (S.d (s + 1))).erase 0,
        ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β j t) * (RatFunc.X ^ j * S.b t) ≠ 0
  · obtain ⟨T, c, h1, h2, h3, h4, h5, h6⟩ := hA β hβ hA1
    exact ⟨T, c, h1, h2, Or.inl ⟨h3, h4, h5, h6⟩⟩
  · rw [not_not] at hA1
    obtain ⟨P, hPm, hP0, hPn, hPeval, hPdvd⟩ := exists_minimal_relation f g hn
    have hε : ∀ H : K[X][X], eps f g hf (embL H) = evalFG f g H := fun H =>
      evalL_embL_compRF f g hf H
    have hPeps : eps f g hf (embL P) = 0 := by rw [hε]; exact hPeval
    have hd0 : 0 ∈ Finset.range (S.d (s + 1)) :=
      Finset.mem_range.mpr (dZ_pos hn _ _)
    have hβ' : eps f g hf (S.G s) ^ S.a s =
        ∑ t ∈ Finset.range (Dr S.a (s + 1)), AMS.substF f hn (β 0 t) * S.b t := by
      rw [hβ, ← Finset.add_sum_erase _ _ hd0, hA1, add_zero]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_zero, one_mul]
    have hle := hR P (fun H hH => (hPdvd H).mp (by rw [← hε]; exact hH)) (fun t => β 0 t) hβ'
    have hge := natDegree_relation_ge f g hf hn S P hPm hPeps
    obtain ⟨T, c, h1, h2, h3⟩ := lemma4_caseB f g hf hn S P hPm hPeps (le_antisymm hle hge)
    refine ⟨T, c, h1, h2, Or.inr ⟨?_, ?_⟩⟩
    · rw [h3]; exact hPeps
    · rw [h3]; exact isPoly_embL P

end Cases

/-- The start: `g_0 = y` (needs `g ≠ 0` for `ε(g_0) ≠ 0`). -/
theorem MLSeq.nonempty_zero (f g : K[X]) (hf : f ≠ 0) (hg : g ≠ 0) :
    Nonempty (MLSeq f g hf 0) := by
  refine ⟨⟨(fun _ => yL), (fun _ => ∅), (fun _ _ => 0), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k _
    have : eps f g hf (yL : LR K) = algebraMap K[X] (RatFunc K) g := evalL_y _ _ _
    rw [this]
    exact RatFunc.algebraMap_ne_zero hg
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)

/-- **B10, extension step.** In case (A) of `lemma4`, `g_{s+1} := P` extends the data, and
`d_{s+1} < d_s`. (Statement change against AMS_Plan2: the extra hypothesis `0 < f.natDegree`, without which
`d_s` can be `0`.) -/
theorem MLSeq.extend {f g : K[X]} {hf : f ≠ 0} (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s)
    (T : Finset Mon) (c : Mon → K)
    (hT : ∀ u ∈ T, yd u < Dr S.a (s + 1))
    (hup : ∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s)
    (hA : eps f g hf (S.next T c) ≠ 0 ∧
          ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
          RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
          ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u) :
    ∃ S' : MLSeq f g hf (s + 1), (∀ k ≤ s, S'.G k = S.G k) ∧ S'.G (s + 1) = S.next T c ∧
      (∀ k < s, S'.T k = S.T k ∧ S'.c k = S.c k) ∧ S'.T s = T ∧ S'.c s = c ∧
      S'.d (s + 2) < S.d (s + 1) := by
  classical
  obtain ⟨Gn, hag, hnext⟩ : ∃ Gn : ℕ → LR K, (∀ l ≤ s, Gn l = S.G l) ∧ Gn (s + 1) = S.next T c :=
    ⟨fun k => if k ≤ s then S.G k else S.next T c, fun l hl => by simp [hl], by simp⟩
  obtain ⟨Tn, cn, hTlt, hclt, hTs, hcs⟩ : ∃ (Tn : ℕ → Finset Mon) (cn : ℕ → Mon → K),
      (∀ k < s, Tn k = S.T k) ∧ (∀ k < s, cn k = S.c k) ∧ Tn s = T ∧ cn s = c :=
    ⟨fun k => if k < s then S.T k else T, fun k => if k < s then S.c k else c,
      fun k hk => by simp [hk], fun k hk => by simp [hk], by simp, by simp⟩
  have hm : ∀ l ≤ s, mOf f g hf Gn l = S.m l := fun l hl => by
    show RatFunc.intDegree (eps f g hf (Gn l)) = RatFunc.intDegree (eps f g hf (S.G l))
    rw [hag l hl]
  have hm1 : mOf f g hf Gn (s + 1) = RatFunc.intDegree (eps f g hf (S.next T c)) := by
    unfold mOf; rw [hnext]
  have ha : ∀ k ≤ s, aOf f g hf Gn k = S.a k := fun k hk =>
    aZ_congr (fun l hl => hm l (by omega))
  have hd : ∀ k ≤ s + 1, dOf f g hf Gn k = S.d k := fun k hk =>
    dZ_congr (fun l hl => hm l (by omega))
  have hw : ∀ k ≤ s, ∀ u, wtOf f g hf Gn k u = S.w k u := fun k hk u =>
    wt_congr (fun l hl => ha l (by omega)) (fun l hl => hm l (by omega)) u
  have hDr : ∀ k ≤ s + 1, Dr (aOf f g hf Gn) k = Dr S.a k := fun k hk =>
    Dr_congr (fun l hl => ha l (by omega))
  have hneZ : 0 < S.d (s + 1) := dZ_pos hn _ _
  refine ⟨⟨Gn, Tn, cn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hag 0 (Nat.zero_le _)]; exact S.G_zero
  · intro k hk
    rcases Nat.lt_or_ge k s with hlt | hge
    · have e := stdComb_congr (G := Gn) (G' := S.G) (a := aOf f g hf Gn) (a' := S.a) (k := k)
        (fun l hl => hag l (by omega)) (fun l hl => ha l (by omega)) (S.T k) (S.c k)
      rw [hag (k + 1) (by omega), hag k (by omega), hTlt k hlt, hclt k hlt, S.G_succ k hlt,
        ha k (by omega), e]
    · have hks : k = s := by omega
      subst hks
      have e := stdComb_congr (G := Gn) (G' := S.G) (a := aOf f g hf Gn) (a' := S.a) (k := k)
        (fun l hl => hag l (by omega)) (fun l hl => ha l (by omega)) T c
      rw [hnext, hag k le_rfl, hTs, hcs, ha k le_rfl, e]
      rfl
  · intro k hk u hu
    rcases Nat.lt_or_ge k s with hlt | hge
    · rw [hTlt k hlt] at hu
      rw [hDr (k + 1) (by omega)]
      exact S.T_lt k hlt u hu
    · have hks : k = s := by omega
      subst hks
      rw [hTs] at hu
      rw [hDr (k + 1) le_rfl]
      exact hT u hu
  · intro k hk
    rcases Nat.lt_or_ge k (s + 1) with hlt | hge
    · rw [hag k (by omega)]; exact S.eps_ne_zero k (by omega)
    · have hks : k = s + 1 := by omega
      subst hks
      rw [hnext]; exact hA.1
  · intro k hk
    rcases Nat.lt_or_ge k s with hlt | hge
    · rw [hd (k + 1) (by omega), hm (k + 1) (by omega)]
      exact S.not_dvd k hlt
    · have hks : k = s := by omega
      subst hks
      rw [hd (k + 1) le_rfl, hm1]
      exact hA.2.1
  · intro k hk u hu hcu
    rcases Nat.lt_or_ge k s with hlt | hge
    · rw [hTlt k hlt] at hu
      rw [hclt k hlt] at hcu
      rw [hw k (by omega) u, ha k (by omega), hm k (by omega)]
      exact S.win_up k hlt u hu hcu
    · have hks : k = s := by omega
      subst hks
      rw [hTs] at hu
      rw [hcs] at hcu
      rw [hw k le_rfl u, ha k le_rfl, hm k le_rfl]
      exact hup u hu hcu
  · intro k hk u hu hcu
    rcases Nat.lt_or_ge k s with hlt | hge
    · rw [hTlt k hlt] at hu
      rw [hclt k hlt] at hcu
      rw [hw k (by omega) u, hm (k + 1) (by omega)]
      exact S.win_low k hlt u hu hcu
    · have hks : k = s := by omega
      subst hks
      rw [hTs] at hu
      rw [hcs] at hcu
      rw [hw k le_rfl u, hm1]
      exact hA.2.2.2 u hu hcu
  · intro k hk
    rcases Nat.lt_or_ge k s with hlt | hge
    · rw [hm (k + 1) (by omega), ha k (by omega), hm k (by omega)]
      exact S.dec k hlt
    · have hks : k = s := by omega
      subst hks
      rw [hm1, ha k le_rfl, hm k le_rfl]
      exact hA.2.2.1
  · refine ⟨fun k hk => hag k hk, hnext, fun k hk => ⟨hTlt k hk, hclt k hk⟩, hTs, hcs, ?_⟩
    show dOf f g hf Gn (s + 2) < S.d (s + 1)
    unfold dOf
    rw [show s + 2 = (s + 1) + 1 from rfl, dZ_succ]
    have h1 : dZ f.natDegree (mOf f g hf Gn) (s + 1) = S.d (s + 1) := hd (s + 1) le_rfl
    rw [h1, hm1]
    have hle : Nat.gcd (S.d (s + 1)) (RatFunc.intDegree (eps f g hf (S.next T c))).natAbs ≤ S.d (s + 1) :=
      Nat.le_of_dvd hneZ (Nat.gcd_dvd_left _ _)
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hA.2.1
      have : S.d (s + 1) ∣ (RatFunc.intDegree (eps f g hf (S.next T c))).natAbs := by
        rw [← h]; exact Nat.gcd_dvd_right _ _
      exact Int.natCast_dvd.mpr this

/-- **B10 (Lemma 5)** from Lemma 4 (`hL4`, the conclusion of AMS_Plan2's `lemma4` for every stage):
the sequence ends with a relation `P = g_s ^ a_s - r_s ∈ K[x][y]`. -/
theorem lemma5_of_lemma4 (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) (hg : g ≠ 0)
    (hL4 : ∀ (s : ℕ) (S : MLSeq f g hf s),
      ∃ (T : Finset Mon) (c : Mon → K),
        (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
        (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
        ((eps f g hf (S.next T c) ≠ 0 ∧
            ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
            RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
            ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u) ∨
          (eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c)))) :
    ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c) := by
  have key : ∀ N : ℕ, ∀ (s : ℕ) (S : MLSeq f g hf s), S.d (s + 1) ≤ N →
      ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
        (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
        (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
        eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c) := by
    intro N
    induction N with
    | zero =>
      intro s S hS
      have := dZ_pos hn (mOf f g hf S.G) (s + 1)
      exact absurd hS (by have : 0 < S.d (s + 1) := this; omega)
    | succ N ih =>
      intro s S hS
      obtain ⟨T, c, hT, hup, hcase⟩ := hL4 s S
      rcases hcase with hA | ⟨h0, hp⟩
      · obtain ⟨S', _, _, _, _, _, hd⟩ := MLSeq.extend hn S T c hT hup hA
        exact ih (s + 1) S' (by show S'.d (s + 2) ≤ N; omega)
      · exact ⟨s, S, T, c, hT, hup, h0, hp⟩
  obtain ⟨S0⟩ := MLSeq.nonempty_zero f g hf hg
  exact key _ 0 S0 le_rfl

end AMS
