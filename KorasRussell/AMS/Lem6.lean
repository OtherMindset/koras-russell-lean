-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 7: Lemma 6 and Lemmas 5+6 from their cores.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std
import KorasRussell.AMS.Eps
import KorasRussell.AMS.Lem4
import KorasRussell.AMS.Lem5

/-!
# Lemma 6 and the combined Lemmas 5 + 6 from their cores

The abstract Lemma 6 (`lemma6_abstract` of AMS_Plan2) and Lemma 5 are hypotheses of `lemma6_of_abstract` and
`lemma56_of`; this file is the (Sonnet-routine) instantiation.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

/-- The statement of `lemma6_abstract` (AMS_Plan2) over a fixed field `K`. -/
def Lemma6Abstract (K : Type*) [Field K] : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ) (m : ℕ → ℤ) (s : ℕ) (G : ℕ → LR K) (T : ℕ → Finset Mon) (c : ℕ → Mon → K),
    (∀ k, 0 < a k) → G 0 = yL →
    (∀ k ≤ s + 1, MonicY (Dr a k) (G k)) →
    (∀ k ≤ s, (∀ u ∈ T k, yd u < Dr a (k + 1)) ∧
      G (k + 1) = G k ^ a k - stdComb G a k (T k) (c k)) →
    (∀ k ≤ s, ∀ u ∈ T k, c k u ≠ 0 → wt n a m k u ≤ (a k : ℤ) * m k) →
    (∀ k < s, ∀ u ∈ T k, c k u ≠ 0 → m (k + 1) < wt n a m k u) →
    (∀ k < s, m (k + 1) < (a k : ℤ) * m k) →
    (∀ k ≤ s, (a k : K) ≠ 0) →
    IsPoly (G (s + 1)) →
    ∀ k ≤ s + 1, IsPoly (G k)

theorem MLSeq.monicY_next {f g : K[X]} {hf : f ≠ 0} {s : ℕ} (hn : 0 < f.natDegree)
    (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K) (hT : ∀ u ∈ T, yd u < Dr S.a (s + 1)) :
    MonicY (Dr S.a (s + 1)) (S.next T c) := by
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  have hmon := S.monicY_G hn
  unfold MLSeq.next
  rw [Dr_succ]
  exact monicY_sub_low (monicY_pow (hmon s le_rfl) _)
    (fun w hw => by
      have := stdComb_support_yd ha hmon (c := c) hT w hw
      rwa [Dr_succ] at this)

/-- **B11 (Lemma 6), instantiated.** Characteristic 0: the `g_k` of a sequence that ends in a
positive `P` are positive. (`ε P = 0` is not needed.) -/
theorem lemma6_of_abstract [CharZero K] (hL6 : Lemma6Abstract K) (f g : K[X]) (hf : f ≠ 0)
    (hn : 0 < f.natDegree) {s : ℕ}
    (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K)
    (hT : ∀ u ∈ T, yd u < Dr S.a (s + 1))
    (hup : ∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s)
    (hpos : IsPoly (S.next T c)) :
    ∀ k ≤ s, IsPoly (S.G k) := by
  classical
  have ha : ∀ l, 0 < S.a l := fun l => aZ_pos hn _ l
  obtain ⟨Gn, hag, hnext⟩ : ∃ Gn : ℕ → LR K, (∀ l ≤ s, Gn l = S.G l) ∧ Gn (s + 1) = S.next T c :=
    ⟨fun k => if k ≤ s then S.G k else S.next T c, fun l hl => by simp [hl], by simp⟩
  obtain ⟨Tn, cn, hTlt, hclt, hTs, hcs⟩ : ∃ (Tn : ℕ → Finset Mon) (cn : ℕ → Mon → K),
      (∀ k < s, Tn k = S.T k) ∧ (∀ k < s, cn k = S.c k) ∧ Tn s = T ∧ cn s = c :=
    ⟨fun k => if k < s then S.T k else T, fun k => if k < s then S.c k else c,
      fun k hk => by simp [hk], fun k hk => by simp [hk], by simp, by simp⟩
  have hH2 : ∀ k ≤ s, (∀ u ∈ Tn k, yd u < Dr S.a (k + 1)) ∧
      Gn (k + 1) = Gn k ^ S.a k - stdComb Gn S.a k (Tn k) (cn k) := by
    intro k hk
    rcases Nat.lt_or_ge k s with hlt | hge
    · have e := stdComb_congr (G := Gn) (G' := S.G) (a := S.a) (a' := S.a) (k := k)
        (fun l hl => hag l (by omega)) (fun l _ => rfl) (S.T k) (S.c k)
      refine ⟨by rw [hTlt k hlt]; exact S.T_lt k hlt, ?_⟩
      rw [hag (k + 1) (by omega), hag k (by omega), hTlt k hlt, hclt k hlt, e]
      exact S.G_succ k hlt
    · have hks : k = s := by omega
      subst hks
      have e := stdComb_congr (G := Gn) (G' := S.G) (a := S.a) (a' := S.a) (k := k)
        (fun l hl => hag l (by omega)) (fun l _ => rfl) T c
      refine ⟨by rw [hTs]; exact hT, ?_⟩
      rw [hnext, hag k le_rfl, hTs, hcs, e]
      rfl
  have h0 : Gn 0 = yL := by rw [hag 0 (Nat.zero_le _)]; exact S.G_zero
  have hmon := monicY_of_rec ha Gn Tn cn s h0 hH2
  have key := hL6 f.natDegree S.a S.m s Gn Tn cn ha h0 hmon hH2
    (by
      intro k hk u hu hcu
      rcases Nat.lt_or_ge k s with hlt | hge
      · rw [hTlt k hlt] at hu; rw [hclt k hlt] at hcu
        exact S.win_up k hlt u hu hcu
      · have hks : k = s := by omega
        subst hks
        rw [hTs] at hu; rw [hcs] at hcu
        exact hup u hu hcu)
    (by
      intro k hk u hu hcu
      rw [hTlt k hk] at hu; rw [hclt k hk] at hcu
      exact S.win_low k hk u hu hcu)
    (fun k hk => S.dec k hk)
    (fun k _ => Nat.cast_ne_zero.mpr (ha k).ne')
    (by rw [hnext]; exact hpos)
  intro k hk
  rw [← hag k hk]
  exact key k (by omega)

/-- **B10 + B11, the form B12 consumes**, from Lemma 5 (`hL5`, AMS_Plan2's `lemma5`) and Lemma 6. -/
theorem lemma56_of [CharZero K] (hL6 : Lemma6Abstract K) (f g : K[X]) (hf : f ≠ 0)
    (hn : 0 < f.natDegree)
    (hL5 : ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c)) :
    ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c) ∧
      MonicY (Dr S.a (s + 1)) (S.next T c) ∧
      ∀ k ≤ s, IsPoly (S.G k) ∧ MonicY (Dr S.a k) (S.G k) := by
  obtain ⟨s, S, T, c, hT, hup, h0, hp⟩ := hL5
  refine ⟨s, S, T, c, hT, h0, hp, MLSeq.monicY_next hn S T c hT, fun k hk => ?_⟩
  exact ⟨lemma6_of_abstract hL6 f g hf hn S T c hT hup hp k hk, S.monicY_G hn k hk⟩

end AMS
