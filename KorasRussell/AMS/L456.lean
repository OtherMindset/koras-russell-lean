-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, Opus file 4: Lemmas 4, 5, 6 without hypotheses.
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import KorasRussell.AMS.Lem5
import KorasRussell.AMS.Lem6
import KorasRussell.AMS.L6Core
import KorasRussell.AMS.L4Rel
import KorasRussell.AMS.L4A

/-!
# Makar-Limanov's Lemmas 4, 5 and 6 (blueprint B9–B11), assembled

The Sonnet files AMS_Lem5 / AMS_Lem6 prove Lemmas 4–6 from the hard halves taken as hypotheses
(`lemma4_of_cases`, `lemma5_of_lemma4`, `lemma6_of_abstract`, `lemma56_of`); the Opus files AMS_L4A,
AMS_L4Rel, AMS_L6Core prove those halves (`lemma4_caseA`, `natDegree_relation_le`, `lemma6_abstract`).
Here they are put together; the statements are those of AMS_Plan2 (namespace `AMS`).
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

/-- The abstract Lemma 6 in the packaged form `Lemma6Abstract K` of AMS_Lem6. -/
theorem lemma6Abstract_holds (K : Type*) [Field K] : Lemma6Abstract K :=
  fun n a m s G T c ha H0 H1 H2 H3 H4 H5 H6 H7 =>
    lemma6_abstract n a m s G T c ha H0 H1 H2 H3 H4 H5 H6 H7

/-- **B9 (Lemma 4).** PROOF_L4_L6.md, Part 2. Given `MLSeq_s`, there is `r_s` (indices `T`,
coefficients `c`) with the upper window `(W)` such that `P = g_s ^ a_s - r_s` is either
**(A)** a new element (`ε P ≠ 0`, `d_s ∤ deg ε P`, `deg ε P < a_s m_s`, lower window) or
**(B)** a relation in `K[x][y]` (`ε P = 0`, `IsPoly P`). Any characteristic. -/
theorem lemma4 (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ} (S : MLSeq f g hf s) :
    ∃ (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      ((eps f g hf (S.next T c) ≠ 0 ∧
          ¬ ((S.d (s + 1) : ℤ) ∣ RatFunc.intDegree (eps f g hf (S.next T c))) ∧
          RatFunc.intDegree (eps f g hf (S.next T c)) < (S.a s : ℤ) * S.m s ∧
          ∀ u ∈ T, c u ≠ 0 → RatFunc.intDegree (eps f g hf (S.next T c)) < S.w s u) ∨
        (eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c))) :=
  lemma4_of_cases f g hf hn S (fun β hβ hA1 => lemma4_caseA f g hf hn S β hβ hA1)
    (fun Q hdvd β hβ => natDegree_relation_le f g hf hn S Q hdvd β hβ)

/-- **B10 (Lemma 5).** The sequence ends with a relation `P = g_s ^ a_s - r_s ∈ K[x][y]`.
Any characteristic. -/
theorem lemma5 (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) (hg : g ≠ 0) :
    ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      (∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s) ∧
      eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c) :=
  lemma5_of_lemma4 f g hf hn hg (fun _ S => lemma4 f g hf hn S)

/-- **B11 (Lemma 6), instantiated.** Characteristic 0: the `g_k` of a sequence that ends in a
positive `P` are positive. -/
theorem lemma6 [CharZero K] (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) {s : ℕ}
    (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K)
    (hT : ∀ u ∈ T, yd u < Dr S.a (s + 1))
    (hup : ∀ u ∈ T, c u ≠ 0 → S.w s u ≤ (S.a s : ℤ) * S.m s)
    (hpos : IsPoly (S.next T c)) :
    ∀ k ≤ s, IsPoly (S.G k) :=
  lemma6_of_abstract (lemma6Abstract_holds K) f g hf hn S T c hT hup hpos

/-- **B10 + B11, the form B12 consumes.** Characteristic 0. -/
theorem lemma56 [CharZero K] (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) (hg : g ≠ 0) :
    ∃ (s : ℕ) (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K),
      (∀ u ∈ T, yd u < Dr S.a (s + 1)) ∧
      eps f g hf (S.next T c) = 0 ∧ IsPoly (S.next T c) ∧
      MonicY (Dr S.a (s + 1)) (S.next T c) ∧
      ∀ k ≤ s, IsPoly (S.G k) ∧ MonicY (Dr S.a k) (S.G k) :=
  lemma56_of (lemma6Abstract_holds K) f g hf hn (lemma5 f g hf hn hg)

end AMS
