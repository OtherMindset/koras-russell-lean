-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, file 1 (statements, numerics, first reduction).
-- Written by Claude Opus 5.5; second pass by Claude Sonnet 5.5. Compiled locally with these imports.
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Abhyankar–Moh–Suzuki: statements, the numerical lemmas, and the reduction to the
# standard-representation theorem

* `AMS.AMSEpimorphism`, `AMS.AMSEmbedding`, `AMS.AMSLineEmbedding`: the target statements,
  stated as propositions (they are not proved here).
* `AMS.std_unique`: degrees of standard monomials `f^e g_0^{j_0} ⋯ g_{N-1}^{j_{N-1}}`
  (`0 ≤ j_k < a_k`) are pairwise distinct (Makar-Limanov, Lemma 3(a)).
* `AMS.richman_numeric`: if `gcd(n, m_0)` is a standard degree with `e ≥ 0`, then
  `n ∣ m_0` or `m_0 ∣ n` (the numerical half of Richman's Proposition 1).
* `AMS.epimorphism_of_stdRepresentation`: the algebraic core `AMS.StdRepresentation`
  (Makar-Limanov's Lemmas 1–6, still to be formalized) implies `AMS.AMSEpimorphism`.

Nothing here assumes the core; the last theorem is an implication between two propositions.
-/

open Polynomial

universe u

namespace AMS

/-! ## The target statements -/

/-- **Abhyankar–Moh–Suzuki, epimorphism form (characteristic 0).** If `K` is a field of
characteristic zero and `f g : K[X]` generate `K[X]` as a `K`-algebra (`K[f, g] = K[X]`), then
`natDegree f ∣ natDegree g` or `natDegree g ∣ natDegree f`. -/
def AMSEpimorphism : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f g : K[X]),
    Algebra.adjoin K ({f, g} : Set K[X]) = ⊤ →
      f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree

/-- **Abhyankar–Moh–Suzuki, embedding form, algebraic version (characteristic 0).** If
`K[X₀, X₁] ⧸ (F) ≅ K[T]` as `K`-algebras, then some `K`-algebra automorphism of `K[X₀, X₁]`
sends `X₀` to `F`. In particular `F` is a variable: `F` and `σ X₁` generate `K[X₀, X₁]`. -/
def AMSEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (F : MvPolynomial (Fin 2) K),
    Nonempty ((MvPolynomial (Fin 2) K ⧸ Ideal.span ({F} : Set (MvPolynomial (Fin 2) K))) ≃ₐ[K] K[X]) →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K, σ (MvPolynomial.X 0) = F

/-- **Abhyankar–Moh–Suzuki, embedding form, geometric version (characteristic 0).** Every closed
embedding `𝔸¹ → 𝔸²`, i.e. every surjective `K`-algebra map `φ : K[X₀, X₁] → K[T]`, is the line
`t ↦ (t, 0)` in suitable coordinates: there is an automorphism `σ` of `K[X₀, X₁]` with
`φ (σ X₀) = T` and `φ (σ X₁) = 0`. -/
def AMSLineEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (φ : MvPolynomial (Fin 2) K →ₐ[K] K[X]),
    Function.Surjective φ →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        φ (σ (MvPolynomial.X 0)) = X ∧ φ (σ (MvPolynomial.X 1)) = 0

/-! ## Standard sequences of degrees -/

/-- `gcdSeq n m k = gcd(n, m 0, …, m (k-1))`; Makar-Limanov's `d_{k-1}` (with `d_{-1} = n`). -/
def gcdSeq (n : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Nat.gcd (gcdSeq n m k) (m k)

/-- `aSeq n m k = gcdSeq n m k / gcdSeq n m (k+1)`; Makar-Limanov's `a_k`, the order of
`m k` modulo `gcdSeq n m k`. -/
def aSeq (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : ℕ := gcdSeq n m k / gcdSeq n m (k + 1)

/-- `D` is a standard degree for `(n; m 0, …, m (N-1))`: `D = e n + ∑_{k<N} j_k m_k` with
`e ≥ 0` and `0 ≤ j_k < a_k`, i.e. the degree of a standard monomial `f^e g_0^{j_0} ⋯`
with a non-negative power of `f`. -/
def IsStdDeg (n : ℕ) (m : ℕ → ℕ) (N D : ℕ) : Prop :=
  ∃ (e : ℕ) (j : ℕ → ℕ), (∀ k < N, j k < aSeq n m k) ∧
    D = e * n + ∑ k ∈ Finset.range N, j k * m k

theorem gcdSeq_zero (n : ℕ) (m : ℕ → ℕ) : gcdSeq n m 0 = n := rfl

theorem gcdSeq_succ (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    gcdSeq n m (k + 1) = Nat.gcd (gcdSeq n m k) (m k) := rfl

theorem gcdSeq_succ_dvd (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : gcdSeq n m (k + 1) ∣ gcdSeq n m k := by
  rw [gcdSeq_succ]
  exact Nat.gcd_dvd_left _ _

theorem gcdSeq_succ_dvd_m (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : gcdSeq n m (k + 1) ∣ m k := by
  rw [gcdSeq_succ]
  exact Nat.gcd_dvd_right _ _

theorem gcdSeq_dvd_of_le (n : ℕ) (m : ℕ → ℕ) (k d : ℕ) : gcdSeq n m (k + d) ∣ gcdSeq n m k := by
  induction d with
  | zero => exact dvd_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (gcdSeq_succ_dvd n m (k + d)).trans ih

theorem gcdSeq_dvd_n (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : gcdSeq n m k ∣ n := by
  have h := gcdSeq_dvd_of_le n m 0 k
  rw [Nat.zero_add, gcdSeq_zero] at h
  exact h

theorem gcdSeq_dvd_m (n : ℕ) (m : ℕ → ℕ) {k N : ℕ} (hk : k < N) : gcdSeq n m N ∣ m k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  rw [hd]
  exact (gcdSeq_dvd_of_le n m (k + 1) d).trans (gcdSeq_succ_dvd_m n m k)

theorem gcdSeq_pos {n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) (k : ℕ) : 0 < gcdSeq n m k := by
  induction k with
  | zero => rw [gcdSeq_zero]; exact hn
  | succ k ih => rw [gcdSeq_succ]; exact Nat.gcd_pos_of_pos_left _ ih

theorem aSeq_pos {n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) (k : ℕ) : 0 < aSeq n m k := by
  show 0 < gcdSeq n m k / gcdSeq n m (k + 1)
  exact Nat.div_pos (Nat.le_of_dvd (gcdSeq_pos hn m k) (gcdSeq_succ_dvd n m k))
    (gcdSeq_pos hn m (k + 1))

/-- **Uniqueness of standard monomials** (Makar-Limanov, Lemma 3(a)): if
`e n + ∑_{k<N} j_k m_k = e' n + ∑_{k<N} j'_k m_k` with `e, e' ∈ ℤ` and `0 ≤ j_k, j'_k < a_k`,
then `e = e'` and `j_k = j'_k` for all `k < N`. -/
theorem std_unique {n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) (N : ℕ) :
    ∀ (e e' : ℤ) (j j' : ℕ → ℕ), (∀ k < N, j k < aSeq n m k) → (∀ k < N, j' k < aSeq n m k) →
      e * (n : ℤ) + ∑ k ∈ Finset.range N, (j k : ℤ) * (m k : ℤ) =
        e' * (n : ℤ) + ∑ k ∈ Finset.range N, (j' k : ℤ) * (m k : ℤ) →
      e = e' ∧ ∀ k < N, j k = j' k := by
  induction N with
  | zero =>
    intro e e' j j' _ _ h
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_right_cancel₀ hn' h
  | succ N ih =>
    intro e e' j j' hj hj' h
    have hjN : j N < aSeq n m N := hj N (Nat.lt_add_one N)
    have hj'N : j' N < aSeq n m N := hj' N (Nat.lt_add_one N)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    -- everything below the top index is divisible by `gcdSeq n m N`
    have hDn : ((gcdSeq n m N : ℕ) : ℤ) ∣ (n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (gcdSeq_dvd_n n m N)
    have hDs : ∀ c : ℕ → ℤ, ((gcdSeq n m N : ℕ) : ℤ) ∣ ∑ k ∈ Finset.range N, c k * (m k : ℤ) := by
      intro c
      apply Finset.dvd_sum
      intro k hk
      exact Dvd.dvd.mul_left
        (Int.natCast_dvd_natCast.mpr (gcdSeq_dvd_m n m (Finset.mem_range.mp hk))) _
    have hx : ((j N : ℤ) - (j' N : ℤ)) * (m N : ℤ) = (e' - e) * (n : ℤ) +
        (∑ k ∈ Finset.range N, (j' k : ℤ) * (m k : ℤ) -
          ∑ k ∈ Finset.range N, (j k : ℤ) * (m k : ℤ)) := by
      linear_combination h
    have hdiv : ((gcdSeq n m N : ℕ) : ℤ) ∣ ((j N : ℤ) - (j' N : ℤ)) * (m N : ℤ) := by
      rw [hx]
      exact dvd_add (Dvd.dvd.mul_left hDn _)
        (dvd_sub (hDs (fun k => (j' k : ℤ))) (hDs (fun k => (j k : ℤ))))
    -- `gcdSeq N = gcdSeq (N+1) * aSeq N` and `m N = gcdSeq (N+1) * b`, with `aSeq N`, `b` coprime
    have hGpos : 0 < gcdSeq n m (N + 1) := gcdSeq_pos hn m (N + 1)
    have haeq : aSeq n m N = gcdSeq n m N / gcdSeq n m (N + 1) := rfl
    have hDa : gcdSeq n m N = gcdSeq n m (N + 1) * aSeq n m N := by
      rw [haeq, Nat.mul_div_cancel' (gcdSeq_succ_dvd n m N)]
    obtain ⟨b, hb⟩ := gcdSeq_succ_dvd_m n m N
    have hbq : m N / gcdSeq n m (N + 1) = b := by
      rw [hb, Nat.mul_div_cancel_left b hGpos]
    have hcop : Nat.Coprime (aSeq n m N) b := by
      rw [← hbq, haeq, gcdSeq_succ]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (gcdSeq_pos hn m N))
    have hxa : ((aSeq n m N : ℕ) : ℤ) ∣ ((j N : ℤ) - (j' N : ℤ)) := by
      have hG0 : ((gcdSeq n m (N + 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
      have e1 : ((gcdSeq n m N : ℕ) : ℤ) =
          ((gcdSeq n m (N + 1) : ℕ) : ℤ) * ((aSeq n m N : ℕ) : ℤ) := by
        exact_mod_cast hDa
      have e2 : ((m N : ℕ) : ℤ) = ((gcdSeq n m (N + 1) : ℕ) : ℤ) * ((b : ℕ) : ℤ) := by
        exact_mod_cast hb
      rw [e1, e2] at hdiv
      have e3 : ((j N : ℤ) - (j' N : ℤ)) * (((gcdSeq n m (N + 1) : ℕ) : ℤ) * ((b : ℕ) : ℤ)) =
          ((gcdSeq n m (N + 1) : ℕ) : ℤ) * (((j N : ℤ) - (j' N : ℤ)) * ((b : ℕ) : ℤ)) := by
        ring
      rw [e3] at hdiv
      have h2 := (mul_dvd_mul_iff_left hG0).mp hdiv
      exact (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right h2
    have htop : j N = j' N := by
      have habs : |((j N : ℤ) - (j' N : ℤ))| < ((aSeq n m N : ℕ) : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have h0 := Int.eq_zero_of_abs_lt_dvd hxa habs
      omega
    rw [htop] at h
    have h2 : e * (n : ℤ) + ∑ k ∈ Finset.range N, (j k : ℤ) * (m k : ℤ) =
        e' * (n : ℤ) + ∑ k ∈ Finset.range N, (j' k : ℤ) * (m k : ℤ) := by
      linear_combination h
    obtain ⟨he, hk⟩ := ih e e' j j' (fun k hk => hj k (Nat.lt_succ_of_lt hk))
      (fun k hk => hj' k (Nat.lt_succ_of_lt hk)) h2
    refine ⟨he, fun k hk' => ?_⟩
    rcases Nat.lt_or_ge k N with hlt | hge
    · exact hk k hlt
    · have hkN : k = N := by omega
      rw [hkN]
      exact htop

/-- **Richman's criterion, numerical half.** Let `n ≥ 1`, `m 0 ≥ 1`, `N ≥ 1`. If
`gcd(n, m 0)` is a standard degree (with a non-negative power `e` of `f`), then
`n ∣ m 0` or `m 0 ∣ n`. -/
theorem richman_numeric {n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) (hm : 0 < m 0) {N : ℕ} (hN : 0 < N)
    (h : IsStdDeg n m N (gcdSeq n m 1)) : n ∣ m 0 ∨ m 0 ∣ n := by
  obtain ⟨e, j, hj, hsum⟩ := h
  have hd1 : gcdSeq n m 1 = Nat.gcd n (m 0) := rfl
  have haS : aSeq n m 0 = n / Nat.gcd n (m 0) := rfl
  rw [hd1] at hsum
  have hdpos : 0 < Nat.gcd n (m 0) := Nat.gcd_pos_of_pos_left _ hn
  have hdn : Nat.gcd n (m 0) ∣ n := Nat.gcd_dvd_left _ _
  have hA : n = Nat.gcd n (m 0) * aSeq n m 0 := by
    rw [haS, Nat.mul_div_cancel' hdn]
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_right n (m 0)
  have hApos : 0 < aSeq n m 0 := aSeq_pos hn m 0
  -- Bezout: `gcd(n, m 0) = n v + m 0 u`
  obtain ⟨u, v, hbez⟩ : ∃ u v : ℤ,
      ((Nat.gcd n (m 0) : ℕ) : ℤ) = (n : ℤ) * v + ((m 0 : ℕ) : ℤ) * u :=
    ⟨_, _, Nat.gcd_eq_gcd_ab n (m 0)⟩
  -- reduce `u` modulo `aSeq n m 0`
  have hAz : (0 : ℤ) < ((aSeq n m 0 : ℕ) : ℤ) := by exact_mod_cast hApos
  obtain ⟨r, hr⟩ : ∃ r : ℕ, u % ((aSeq n m 0 : ℕ) : ℤ) = (r : ℤ) :=
    Int.eq_ofNat_of_zero_le (Int.emod_nonneg u hAz.ne')
  have hrlt : r < aSeq n m 0 := by
    have h1 := Int.emod_lt_of_pos u hAz
    rw [hr] at h1
    exact_mod_cast h1
  have hdiv := Int.emod_add_ediv_mul u ((aSeq n m 0 : ℕ) : ℤ)
  rw [hr] at hdiv
  have hAZ : (n : ℤ) = ((Nat.gcd n (m 0) : ℕ) : ℤ) * ((aSeq n m 0 : ℕ) : ℤ) := by
    exact_mod_cast hA
  have hBZ : ((m 0 : ℕ) : ℤ) = ((Nat.gcd n (m 0) : ℕ) : ℤ) * ((B : ℕ) : ℤ) := by
    exact_mod_cast hB
  -- `gcd(n, m 0) = r m_0 + (v + q B) n` with `0 ≤ r < a_0`
  have hcomb : ((Nat.gcd n (m 0) : ℕ) : ℤ) =
      (v + u / ((aSeq n m 0 : ℕ) : ℤ) * ((B : ℕ) : ℤ)) * (n : ℤ) + (r : ℤ) * ((m 0 : ℕ) : ℤ) := by
    linear_combination hbez - ((m 0 : ℕ) : ℤ) * hdiv
      + u / ((aSeq n m 0 : ℕ) : ℤ) * ((aSeq n m 0 : ℕ) : ℤ) * hBZ
      - u / ((aSeq n m 0 : ℕ) : ℤ) * ((B : ℕ) : ℤ) * hAZ
  have hsumZ : ((Nat.gcd n (m 0) : ℕ) : ℤ) =
      (e : ℤ) * (n : ℤ) + ∑ k ∈ Finset.range N, (j k : ℤ) * (m k : ℤ) := by
    exact_mod_cast hsum
  have hs : ∑ k ∈ Finset.range N, (((if k = 0 then r else 0 : ℕ)) : ℤ) * (m k : ℤ) =
      (r : ℤ) * ((m 0 : ℕ) : ℤ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr hN) h0
  have heq : (e : ℤ) * (n : ℤ) + ∑ k ∈ Finset.range N, (j k : ℤ) * (m k : ℤ) =
      (v + u / ((aSeq n m 0 : ℕ) : ℤ) * ((B : ℕ) : ℤ)) * (n : ℤ) +
        ∑ k ∈ Finset.range N, (((if k = 0 then r else 0 : ℕ)) : ℤ) * (m k : ℤ) := by
    rw [hs]
    linear_combination hcomb - hsumZ
  have hj' : ∀ k < N, (if k = 0 then r else 0) < aSeq n m k := by
    intro k _
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0]
      exact hrlt
    · rw [ite_eq_right hk0]
      exact aSeq_pos hn m k
  have key := std_unique hn m N (e : ℤ) (v + u / ((aSeq n m 0 : ℕ) : ℤ) * ((B : ℕ) : ℤ)) j
    (fun k => if k = 0 then r else 0) hj hj' heq
  have hfin : Nat.gcd n (m 0) = e * n + r * m 0 := by
    have hz : ((Nat.gcd n (m 0) : ℕ) : ℤ) = (e : ℤ) * (n : ℤ) + (r : ℤ) * ((m 0 : ℕ) : ℤ) := by
      linear_combination hcomb - (n : ℤ) * key.1
    exact_mod_cast hz
  have hdle_n : Nat.gcd n (m 0) ≤ n := Nat.le_of_dvd hn hdn
  have hdle_m : Nat.gcd n (m 0) ≤ m 0 := Nat.le_of_dvd hm (Nat.gcd_dvd_right n (m 0))
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · left
    rw [hr0, Nat.zero_mul, Nat.add_zero] at hfin
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with he | he
      · rw [he, Nat.zero_mul] at hfin
        omega
      · exact he
    have hle : n ≤ e * n := Nat.le_mul_of_pos_left n he
    have hn_eq : Nat.gcd n (m 0) = n := by omega
    rw [← hn_eq]
    exact Nat.gcd_dvd_right n (m 0)
  · right
    have hle : m 0 ≤ r * m 0 := Nat.le_mul_of_pos_left (m 0) hr0
    have hm_eq : Nat.gcd n (m 0) = m 0 := by omega
    rw [← hm_eq]
    exact Nat.gcd_dvd_left n (m 0)

/-! ## The algebraic core and the reduction -/

/-- **Standard representation (algebraic core; Makar-Limanov's Lemmas 1–6, to be formalized).**
For `K` of characteristic zero and `f, g ∈ K[X]` with `deg f ≥ 1` there are `N ≥ 1` and degrees
`m 0 = deg g, m 1, …, m (N-1)` (those of Makar-Limanov's `g_0 = g, g_1, …`) such that every
nonzero element of `K[f, g]` has a standard degree, with a non-negative power of `f`. -/
def StdRepresentation : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f g : K[X]), 0 < f.natDegree →
    ∃ (N : ℕ) (m : ℕ → ℕ), 0 < N ∧ m 0 = g.natDegree ∧
      ∀ h ∈ Algebra.adjoin K ({f, g} : Set K[X]), h ≠ 0 →
        IsStdDeg f.natDegree m N h.natDegree

/-- The algebraic core implies the epimorphism form of Abhyankar–Moh–Suzuki: apply it to
`X ^ gcd(deg f, deg g) ∈ K[f, g] = K[X]` and use `richman_numeric`. -/
theorem epimorphism_of_stdRepresentation (H : StdRepresentation.{u}) : AMSEpimorphism.{u} := by
  intro K _ _ f g hfg
  by_cases hf : f.natDegree = 0
  · right
    rw [hf]
    exact dvd_zero _
  by_cases hg : g.natDegree = 0
  · left
    rw [hg]
    exact dvd_zero _
  obtain ⟨N, m, hN, hm0, hrep⟩ := H K f g (Nat.pos_of_ne_zero hf)
  have hmem : ((X : K[X]) ^ (gcdSeq f.natDegree m 1)) ∈ Algebra.adjoin K ({f, g} : Set K[X]) := by
    rw [hfg]
    exact Algebra.mem_top
  have hne : ((X : K[X]) ^ (gcdSeq f.natDegree m 1)) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hstd := hrep _ hmem hne
  rw [natDegree_X_pow] at hstd
  have hm0pos : 0 < m 0 := by
    rw [hm0]
    exact Nat.pos_of_ne_zero hg
  have hres := richman_numeric (Nat.pos_of_ne_zero hf) m hm0pos hN hstd
  rw [hm0] at hres
  exact hres

end AMS
