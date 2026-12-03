-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 2, file 4: the shape of B12 and B13.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Adjoin.Basic
import KorasRussell.AMS.Core1
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Subst

/-!
# The last step of the representation (blueprint B12) and the shape of B13

If `h ∈ K[z]` is a sum `∑_b δ_b(f) · M_b` with `δ_b ∈ K[x]` nonzero and `M_b ∈ K(z)` nonzero whose
degrees are `∑_k j_k m_k` for pairwise distinct standard exponent vectors `j` (`0 ≤ j_k < a_k`), then
`deg h` is a standard degree with a non-negative power of `f`
(`AMS.isStdDeg_of_representation`). The distinctness of the degrees of the summands is
`AMS.std_unique` (Makar-Limanov, Lemma 3(a)); the absence of cancellation is `AMS.exists_intDegree_sum`.

`AMS.StdRepAt K f g N m` is the statement that every nonzero element of `K[f, g]` has a standard
degree for `(deg f; m_0, …, m_{N-1})`; `AMS.stdRepresentation_of_forall` is the assembly (B13).
-/

open Polynomial

universe u

namespace AMS

variable {K : Type*} [Field K]

/-- **B12, degree step.** `h = ∑_{i ∈ s} δ_i(f) · M_i` with `δ_i ≠ 0`, `M_i ≠ 0`, `deg M_i = ∑ j_i,k m_k`,
`j_i` standard and pairwise distinct, `s` nonempty: then `deg h` is a standard degree. -/
theorem isStdDeg_of_representation {ι : Type*} (f h : K[X]) (hf : 0 < f.natDegree) (m : ℕ → ℕ)
    (N : ℕ) (s : Finset ι) (hs : s.Nonempty) (c : ι → K[X]) (M : ι → RatFunc K) (j : ι → ℕ → ℕ)
    (hc : ∀ i ∈ s, c i ≠ 0) (hM : ∀ i ∈ s, M i ≠ 0)
    (hdeg : ∀ i ∈ s, RatFunc.intDegree (M i) = ∑ k ∈ Finset.range N, (j i k : ℤ) * (m k : ℤ))
    (hstd : ∀ i ∈ s, ∀ k < N, j i k < aSeq f.natDegree m k)
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, (∀ k < N, j i k = j i' k) → i = i')
    (hsum : algebraMap K[X] (RatFunc K) h =
      ∑ i ∈ s, algebraMap K[X] (RatFunc K) ((c i).comp f) * M i) :
    h ≠ 0 ∧ IsStdDeg f.natDegree m N h.natDegree := by
  have hterm : ∀ i ∈ s, algebraMap K[X] (RatFunc K) ((c i).comp f) * M i ≠ 0 := by
    intro i hi
    exact mul_ne_zero (RatFunc.algebraMap_ne_zero (comp_ne_zero_of_natDegree_pos hf (hc i hi)))
      (hM i hi)
  have hdt : ∀ i ∈ s, RatFunc.intDegree (algebraMap K[X] (RatFunc K) ((c i).comp f) * M i) =
      ((c i).natDegree : ℤ) * (f.natDegree : ℤ) +
        ∑ k ∈ Finset.range N, (j i k : ℤ) * (m k : ℤ) := by
    intro i hi
    rw [RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero
      (comp_ne_zero_of_natDegree_pos hf (hc i hi))) (hM i hi), intDegree_comp, hdeg i hi]
    push_cast
    ring
  have hinj' : Set.InjOn
      (fun i => RatFunc.intDegree (algebraMap K[X] (RatFunc K) ((c i).comp f) * M i)) s := by
    intro i hi i' hi' heq
    simp only at heq
    rw [hdt i hi, hdt i' hi'] at heq
    obtain ⟨_, hj⟩ := std_unique hf m N _ _ (j i) (j i') (hstd i hi) (hstd i' hi') heq
    exact hinj i hi i' hi' hj
  obtain ⟨i, hi, hne, hd, _⟩ := exists_intDegree_sum s hs
    (fun i => algebraMap K[X] (RatFunc K) ((c i).comp f) * M i) hterm hinj'
  rw [← hsum] at hne hd
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hne
    exact hne rfl
  refine ⟨hh, (c i).natDegree, j i, hstd i hi, ?_⟩
  have h1 : RatFunc.intDegree (algebraMap K[X] (RatFunc K) h) = (h.natDegree : ℤ) :=
    RatFunc.intDegree_polynomial
  rw [h1, hdt i hi] at hd
  have : (h.natDegree : ℤ) = (((c i).natDegree * f.natDegree +
      ∑ k ∈ Finset.range N, j i k * m k : ℕ) : ℤ) := by
    rw [hd]
    push_cast
    ring
  exact_mod_cast this

/-- Every nonzero element of `K[f, g]` has a standard degree for `(deg f; m_0, …, m_{N-1})`. -/
def StdRepAt (K : Type*) [Field K] (f g : K[X]) (N : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ h ∈ Algebra.adjoin K ({f, g} : Set K[X]), h ≠ 0 → IsStdDeg f.natDegree m N h.natDegree

/-- **B13, assembly.** If for every field `K` of characteristic zero and every `f, g` with `deg f > 0`
there are `N > 0` and degrees `m` with `m_0 = deg g` and `StdRepAt K f g N m`, then
`AMS.StdRepresentation` holds. -/
theorem stdRepresentation_of_forall
    (H : ∀ (K : Type u) [Field K] [CharZero K] (f g : K[X]), 0 < f.natDegree →
      ∃ (N : ℕ) (m : ℕ → ℕ), 0 < N ∧ m 0 = g.natDegree ∧ StdRepAt K f g N m) :
    StdRepresentation.{u} := by
  intro K _ _ f g hf
  exact H K f g hf

end AMS
