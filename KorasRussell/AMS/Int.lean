-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 1: mixed-radix digits, integer gcd sequence, weights.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KorasRussell.AMS.Lring

/-!
# Integer degree sequences and weights (Makar-Limanov's Lemmas 3, 4 with `m_k ∈ ℤ`)

* `Dr a k = a 0 ⋯ a (k-1)`, `digit a l t` (mixed-radix digit), `wt n a m k u` (the `z`-degree of a standard
  monomial with leading monomial `u`), `dZ n m k = gcd(n, |m 0|, …, |m (k-1)|)`, `aZ`.
* `Dr_mul_dZ`, `dZ_dvd_aZ_mul`, `dZ_dvd_wt`: divisibility facts.
* `std_unique_int`: the integer version of `AMS.std_unique`.
* `sum_digit_mul_Dr`, `wt_shift`, `wt_succ_of_lt`, `wt_injective`, `basis_residues`.
-/

namespace AMS

/-- `Dr a k = a 0 * ⋯ * a (k - 1)` (the same as `AMS.MixedRadix.D` in AMS_Core2). -/
def Dr (a : ℕ → ℕ) (k : ℕ) : ℕ := ∏ l ∈ Finset.range k, a l

/-- The `l`-th mixed-radix digit of `t`. -/
def digit (a : ℕ → ℕ) (l t : ℕ) : ℕ := t / Dr a l % a l

/-- `wt_k(u) = n · xe u + ∑_{l ≤ k} digit_l(yd u) · m_l`, the `z`-degree of `ε(S_k(u))`. -/
def wt (n : ℕ) (a : ℕ → ℕ) (m : ℕ → ℤ) (k : ℕ) (u : Mon) : ℤ :=
  (n : ℤ) * xe u + ∑ l ∈ Finset.range (k + 1), (digit a l (yd u) : ℤ) * m l

/-- `dZ n m k = gcd(n, |m 0|, …, |m (k - 1)|)`: Makar-Limanov's `d_{k-1}` (`dZ n m 0 = n = d_{-1}`).
Integer `m`: the degrees `m_k` can be negative before Lemma 6 is proved. Definitionally
`AMS.gcdSeq n (fun k => (m k).natAbs)` of AMS_Core1. -/
def dZ (n : ℕ) (m : ℕ → ℤ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Nat.gcd (dZ n m k) (m k).natAbs

/-- `aZ n m k = d_{k-1} / d_k`, Makar-Limanov's `a_k`. -/
def aZ (n : ℕ) (m : ℕ → ℤ) (k : ℕ) : ℕ := dZ n m k / dZ n m (k + 1)

section Numbers

theorem Dr_zero (a : ℕ → ℕ) : Dr a 0 = 1 := by simp [Dr]

theorem Dr_succ (a : ℕ → ℕ) (k : ℕ) : Dr a (k + 1) = Dr a k * a k := by
  simp [Dr, Finset.prod_range_succ]

theorem Dr_pos {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (k : ℕ) : 0 < Dr a k := by
  induction k with
  | zero => rw [Dr_zero]; exact Nat.one_pos
  | succ k ih => rw [Dr_succ]; exact Nat.mul_pos ih (ha k)

theorem dZ_zero (n : ℕ) (m : ℕ → ℤ) : dZ n m 0 = n := rfl

theorem dZ_succ (n : ℕ) (m : ℕ → ℤ) (k : ℕ) :
    dZ n m (k + 1) = Nat.gcd (dZ n m k) (m k).natAbs := rfl

theorem dZ_succ_dvd (n : ℕ) (m : ℕ → ℤ) (k : ℕ) : dZ n m (k + 1) ∣ dZ n m k := by
  rw [dZ_succ]; exact Nat.gcd_dvd_left _ _

theorem dZ_succ_dvd_m (n : ℕ) (m : ℕ → ℤ) (k : ℕ) : dZ n m (k + 1) ∣ (m k).natAbs := by
  rw [dZ_succ]; exact Nat.gcd_dvd_right _ _

theorem dZ_dvd_of_le (n : ℕ) (m : ℕ → ℤ) (k d : ℕ) : dZ n m (k + d) ∣ dZ n m k := by
  induction d with
  | zero => exact dvd_rfl
  | succ d ih => exact (dZ_succ_dvd n m (k + d)).trans ih

theorem dZ_dvd_n (n : ℕ) (m : ℕ → ℤ) (k : ℕ) : dZ n m k ∣ n := by
  have h := dZ_dvd_of_le n m 0 k
  rwa [Nat.zero_add, dZ_zero] at h

theorem dZ_dvd_m (n : ℕ) (m : ℕ → ℤ) {k N : ℕ} (hk : k < N) : dZ n m N ∣ (m k).natAbs := by
  obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
  exact (dZ_dvd_of_le n m (k + 1) d).trans (dZ_succ_dvd_m n m k)

theorem dZ_pos {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) : 0 < dZ n m k := by
  induction k with
  | zero => rw [dZ_zero]; exact hn
  | succ k ih => rw [dZ_succ]; exact Nat.gcd_pos_of_pos_left _ ih

theorem aZ_pos {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) : 0 < aZ n m k :=
  Nat.div_pos (Nat.le_of_dvd (dZ_pos hn m k) (dZ_succ_dvd n m k)) (dZ_pos hn m (k + 1))

theorem dZ_eq_mul (n : ℕ) (m : ℕ → ℤ) (k : ℕ) : dZ n m k = dZ n m (k + 1) * aZ n m k := by
  unfold aZ
  rw [Nat.mul_div_cancel' (dZ_succ_dvd n m k)]

/-- 1.1(c): `D_{k+1} · d_k = n`. -/
theorem Dr_mul_dZ {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) :
    Dr (aZ n m) (k + 1) * dZ n m (k + 1) = n := by
  have key : ∀ k, Dr (aZ n m) k * dZ n m k = n := by
    intro k
    induction k with
    | zero => rw [Dr_zero, dZ_zero, Nat.one_mul]
    | succ k ih =>
      calc Dr (aZ n m) (k + 1) * dZ n m (k + 1)
          = Dr (aZ n m) k * (dZ n m (k + 1) * aZ n m k) := by rw [Dr_succ]; ring
        _ = Dr (aZ n m) k * dZ n m k := by rw [← dZ_eq_mul n m k]
        _ = n := ih
  exact key (k + 1)

/-- 1.1(d): `d_{k-1} ∣ a_k m_k`. -/
theorem dZ_dvd_aZ_mul {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) :
    (dZ n m k : ℤ) ∣ (aZ n m k : ℤ) * m k := by
  obtain ⟨b, hb⟩ := dZ_succ_dvd_m n m k
  have h1 : (dZ n m k : ℤ) = (dZ n m (k + 1) : ℤ) * (aZ n m k : ℤ) := by
    exact_mod_cast dZ_eq_mul n m k
  have hb' : ((m k).natAbs : ℤ) = (dZ n m (k + 1) : ℤ) * (b : ℤ) := by exact_mod_cast hb
  have hdvd : (dZ n m k : ℤ) ∣ (aZ n m k : ℤ) * ((m k).natAbs : ℤ) :=
    ⟨b, by rw [hb', h1]; ring⟩
  rcases Int.natAbs_eq (m k) with h | h
  · rw [h]; exact hdvd
  · rw [h, mul_neg]; exact (dvd_neg).mpr hdvd

/-- 1.1(a) and 1.6: `d_k ∣ wt_k(t, 0)`. -/
theorem dZ_dvd_wt (n : ℕ) (m : ℕ → ℤ) (k t : ℕ) :
    (dZ n m (k + 1) : ℤ) ∣ wt n (aZ n m) m k (mon t 0) := by
  unfold wt
  simp only [xe_mon, yd_mon, mul_zero, zero_add]
  apply Finset.dvd_sum
  intro l hl
  apply Dvd.dvd.mul_left
  have hl' : l < k + 1 := Finset.mem_range.mp hl
  exact Int.natCast_dvd.mpr (dZ_dvd_m n m hl')

/-- 1.2: integer version of `AMS.std_unique` (AMS_Core1), needed because `m_k ∈ ℤ` in B9/B10. -/
theorem std_unique_int {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) :
    ∀ (e e' : ℤ) (j j' : ℕ → ℕ), (∀ l ≤ k, j l < aZ n m l) → (∀ l ≤ k, j' l < aZ n m l) →
      e * n + ∑ l ∈ Finset.range (k + 1), (j l : ℤ) * m l =
        e' * n + ∑ l ∈ Finset.range (k + 1), (j' l : ℤ) * m l →
      e = e' ∧ ∀ l ≤ k, j l = j' l := by
  have main : ∀ N : ℕ, ∀ (e e' : ℤ) (j j' : ℕ → ℕ), (∀ l < N, j l < aZ n m l) →
      (∀ l < N, j' l < aZ n m l) →
      e * n + ∑ l ∈ Finset.range N, (j l : ℤ) * m l =
        e' * n + ∑ l ∈ Finset.range N, (j' l : ℤ) * m l →
      e = e' ∧ ∀ l < N, j l = j' l := by
    intro N
    induction N with
    | zero =>
      intro e e' j j' _ _ h
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h
      refine ⟨?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
      have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      exact mul_right_cancel₀ hn' h
    | succ N ih =>
      intro e e' j j' hj hj' h
      have hjN : j N < aZ n m N := hj N (Nat.lt_add_one N)
      have hj'N : j' N < aZ n m N := hj' N (Nat.lt_add_one N)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
      have hDn : ((dZ n m N : ℕ) : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (dZ_dvd_n n m N)
      have hDs : ∀ c : ℕ → ℤ, ((dZ n m N : ℕ) : ℤ) ∣ ∑ l ∈ Finset.range N, c l * m l := by
        intro c
        apply Finset.dvd_sum
        intro l hl
        exact Dvd.dvd.mul_left (Int.natCast_dvd.mpr (dZ_dvd_m n m (Finset.mem_range.mp hl))) _
      have hx : ((j N : ℤ) - (j' N : ℤ)) * m N = (e' - e) * (n : ℤ) +
          (∑ l ∈ Finset.range N, (j' l : ℤ) * m l - ∑ l ∈ Finset.range N, (j l : ℤ) * m l) := by
        linear_combination h
      have hdiv : ((dZ n m N : ℕ) : ℤ) ∣ ((j N : ℤ) - (j' N : ℤ)) * m N := by
        rw [hx]
        exact dvd_add (Dvd.dvd.mul_left hDn _)
          (dvd_sub (hDs (fun l => (j' l : ℤ))) (hDs (fun l => (j l : ℤ))))
      have hGpos : 0 < dZ n m (N + 1) := dZ_pos hn m (N + 1)
      have hDa := dZ_eq_mul n m N
      obtain ⟨b, hb⟩ := dZ_succ_dvd_m n m N
      have hcop : Nat.Coprime (aZ n m N) b := by
        have hbq : (m N).natAbs / dZ n m (N + 1) = b := by
          rw [hb, Nat.mul_div_cancel_left b hGpos]
        rw [← hbq]
        unfold aZ
        rw [dZ_succ]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (dZ_pos hn m N))
      have hxa : ((aZ n m N : ℕ) : ℤ) ∣ ((j N : ℤ) - (j' N : ℤ)) := by
        have h3 := Int.natAbs_dvd_natAbs.mpr hdiv
        rw [Int.natAbs_mul, hDa, Int.natAbs_natCast, hb] at h3
        have h4 : dZ n m (N + 1) * aZ n m N ∣ dZ n m (N + 1) * (((j N : ℤ) - (j' N : ℤ)).natAbs * b) := by
          rw [← mul_assoc, mul_comm (dZ n m (N + 1)) _, mul_assoc]
          simpa [mul_comm, mul_left_comm, mul_assoc] using h3
        have h5 := (Nat.mul_dvd_mul_iff_left hGpos).mp h4
        have h6 : aZ n m N ∣ ((j N : ℤ) - (j' N : ℤ)).natAbs := hcop.dvd_of_dvd_mul_right h5
        exact Int.natCast_dvd.mpr h6
      have htop : j N = j' N := by
        have habs : |((j N : ℤ) - (j' N : ℤ))| < ((aZ n m N : ℕ) : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have h0 := Int.eq_zero_of_abs_lt_dvd hxa habs
        omega
      rw [htop] at h
      have h2 : e * (n : ℤ) + ∑ l ∈ Finset.range N, (j l : ℤ) * m l =
          e' * (n : ℤ) + ∑ l ∈ Finset.range N, (j' l : ℤ) * m l := by
        linear_combination h
      obtain ⟨he, hk⟩ := ih e e' j j' (fun l hl => hj l (Nat.lt_succ_of_lt hl))
        (fun l hl => hj' l (Nat.lt_succ_of_lt hl)) h2
      refine ⟨he, fun l hl' => ?_⟩
      rcases Nat.lt_or_ge l N with hlt | hge
      · exact hk l hlt
      · have hlN : l = N := by omega
        rw [hlN]
        exact htop
  intro e e' j j' hj hj' h
  obtain ⟨h1, h2⟩ := main (k + 1) e e' j j' (fun l hl => hj l (by omega))
    (fun l hl => hj' l (by omega)) h
  exact ⟨h1, fun l hl => h2 l (by omega)⟩

/-- Partial sums of digits: `∑_{l<k} digit_l(t) D_l = t mod D_k`. -/
theorem sum_digit_mul_Dr_mod (a : ℕ → ℕ) (t k : ℕ) :
    ∑ l ∈ Finset.range k, digit a l t * Dr a l = t % Dr a k := by
  induction k with
  | zero => simp [Dr_zero, Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Dr_succ, Nat.mod_mul]
    unfold digit
    ring

/-- 1.3(b): the digits of `t < D_{k+1}` reconstruct `t`. -/
theorem sum_digit_mul_Dr {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {k t : ℕ} (ht : t < Dr a (k + 1)) :
    ∑ l ∈ Finset.range (k + 1), digit a l t * Dr a l = t := by
  rw [sum_digit_mul_Dr_mod, Nat.mod_eq_of_lt ht]

theorem digit_lt {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (l t : ℕ) : digit a l t < a l :=
  Nat.mod_lt _ (ha l)

theorem digit_of_lt {a : ℕ → ℕ} {l t : ℕ} (ht : t < Dr a l) : digit a l t = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt ht]
  simp

/-- 1.3(d): `wt` does not depend on `k` once `t < D_{k+1}`. -/
theorem wt_succ_of_lt (n : ℕ) {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (m : ℕ → ℤ) {k : ℕ} {u : Mon}
    (hu : yd u < Dr a (k + 1)) : wt n a m (k + 1) u = wt n a m k u := by
  unfold wt
  rw [Finset.sum_range_succ _ (k + 1), digit_of_lt hu]
  simp

theorem digit_shift {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) {k t : ℕ} (ht : t < Dr a k) {l : ℕ}
    (hl : l < k) :
    digit a l (t + (a k - 1) * Dr a k) = digit a l t := by
  obtain ⟨R, hR⟩ : Dr a l * a l ∣ Dr a k := by
    obtain ⟨d, rfl⟩ : ∃ d, k = l + 1 + d := ⟨k - (l + 1), by omega⟩
    rw [← Dr_succ]
    unfold Dr
    exact ⟨_, (Finset.prod_range_mul_prod_Ico a (show l + 1 ≤ l + 1 + d by omega)).symm⟩
  unfold digit
  have hDl := Dr_pos ha l
  rw [hR]
  have : t + (a k - 1) * (Dr a l * a l * R) = t + (a k - 1) * a l * R * Dr a l := by ring
  rw [this, Nat.add_mul_div_right _ _ hDl]
  have h2 : t / Dr a l + (a k - 1) * a l * R = t / Dr a l + a l * ((a k - 1) * R) := by ring
  rw [h2, Nat.add_mul_mod_self_left]

/-- 1.3(e): the shift `t ↦ t + (a_k - 1) D_k` (`t < D_k`) adds `(a_k - 1) m_k` to the weight. -/
theorem wt_shift (n : ℕ) {a : ℕ → ℕ} (ha : ∀ l, 0 < a l) (m : ℕ → ℤ) {k t : ℕ}
    (ht : t < Dr a k) (i : ℤ) :
    wt n a m k (mon (t + (a k - 1) * Dr a k) i) = wt n a m k (mon t i) + ((a k : ℤ) - 1) * m k := by
  unfold wt
  simp only [xe_mon, yd_mon]
  rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
  have hs : ∑ l ∈ Finset.range k, (digit a l (t + (a k - 1) * Dr a k) : ℤ) * m l =
      ∑ l ∈ Finset.range k, (digit a l t : ℤ) * m l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [digit_shift ha ht (Finset.mem_range.mp hl)]
  rw [hs, digit_of_lt ht]
  have hk : digit a k (t + (a k - 1) * Dr a k) = a k - 1 := by
    unfold digit
    have hD := Dr_pos ha k
    rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt ht, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by have := ha k; omega)
  rw [hk]
  have h1 : 1 ≤ a k := ha k
  push_cast [Nat.cast_sub h1]
  ring

/-- 1.6: `wt_k` is injective on `[0, D_{k+1}) × ℤ`. -/
theorem wt_injective {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) {u v : Mon}
    (hu : yd u < Dr (aZ n m) (k + 1)) (hv : yd v < Dr (aZ n m) (k + 1))
    (h : wt n (aZ n m) m k u = wt n (aZ n m) m k v) : u = v := by
  have ha := aZ_pos hn m
  unfold wt at h
  obtain ⟨he, hj⟩ := std_unique_int hn m k (xe u) (xe v) (fun l => digit (aZ n m) l (yd u))
    (fun l => digit (aZ n m) l (yd v)) (fun l _ => digit_lt ha l _) (fun l _ => digit_lt ha l _)
    (by simpa [mul_comm] using h)
  have hy : yd u = yd v := by
    rw [← sum_digit_mul_Dr ha hu, ← sum_digit_mul_Dr ha hv]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hj l (by have := Finset.mem_range.mp hl; omega)]
  rw [eq_mon_of_yd (rfl : yd u = yd u), eq_mon_of_yd (rfl : yd v = yd v), hy, he]

/-- 1.7: the degrees `j + wt_s(t, 0)` of the basis `z^j b_t` are pairwise distinct mod `n`. -/
theorem basis_residues {n : ℕ} (hn : 0 < n) (m : ℕ → ℤ) (k : ℕ) {j j' t t' : ℕ}
    (hj : j < dZ n m (k + 1)) (hj' : j' < dZ n m (k + 1))
    (ht : t < Dr (aZ n m) (k + 1)) (ht' : t' < Dr (aZ n m) (k + 1))
    (h : ((j : ℤ) + wt n (aZ n m) m k (mon t 0)) % n =
      ((j' : ℤ) + wt n (aZ n m) m k (mon t' 0)) % n) :
    j = j' ∧ t = t' := by
  have ha := aZ_pos hn m
  have hnd : ((dZ n m (k + 1) : ℕ) : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (dZ_dvd_n n m _)
  have hd := (Int.modEq_iff_dvd.mp h)
  have hd' := hnd.trans hd
  have hA := dZ_dvd_wt n m k t
  have hB := dZ_dvd_wt n m k t'
  have hjj : ((dZ n m (k + 1) : ℕ) : ℤ) ∣ ((j' : ℤ) - j) := by
    have : ((j' : ℤ) - j) = ((j' : ℤ) + wt n (aZ n m) m k (mon t' 0) -
        ((j : ℤ) + wt n (aZ n m) m k (mon t 0))) - (wt n (aZ n m) m k (mon t' 0)) +
          wt n (aZ n m) m k (mon t 0) := by ring
    rw [this]
    exact dvd_add (dvd_sub hd' hB) hA
  have hjeq : j = j' := by
    have habs : |((j' : ℤ) - j)| < ((dZ n m (k + 1) : ℕ) : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hjj habs
    omega
  refine ⟨hjeq, ?_⟩
  subst hjeq
  obtain ⟨c, hc⟩ := hd
  have hc' : wt n (aZ n m) m k (mon t 0) = (n : ℤ) * (-c) + wt n (aZ n m) m k (mon t' 0) := by
    linarith
  unfold wt at hc'
  simp only [xe_mon, yd_mon, mul_zero, zero_add] at hc'
  obtain ⟨-, hdig⟩ := std_unique_int hn m k 0 (-c) (fun l => digit (aZ n m) l t)
    (fun l => digit (aZ n m) l t') (fun l _ => digit_lt ha l _) (fun l _ => digit_lt ha l _)
    (by simpa [mul_comm] using hc')
  rw [← sum_digit_mul_Dr ha ht, ← sum_digit_mul_Dr ha ht']
  apply Finset.sum_congr rfl
  intro l hl
  rw [hdig l (by have := Finset.mem_range.mp hl; omega)]

end Numbers

end AMS
