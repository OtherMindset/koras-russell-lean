-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, Abhyankar-Moh-Suzuki formalization, session 3, file 4: the evaluation eps and the sequences MLSeq.
-- Written by Claude Sonnet 5.5; second pass by Claude Opus 5.5. Compiled locally with these imports.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import KorasRussell.AMS.Subst
import KorasRussell.AMS.Deg1
import KorasRussell.AMS.Lring
import KorasRussell.AMS.Int
import KorasRussell.AMS.Gap
import KorasRussell.AMS.Std

/-!
# `ε : L → K(z)` on standard monomials, and the data `MLSeq` of Makar-Limanov's algorithm

* `eps f g hf : LR K →ₐ[K] RatFunc K` (`x ↦ f`, `y ↦ g`), `mOf` (`m_k = deg ε(g_k) ∈ ℤ`), `aOf`, `dOf`, `wtOf`.
* `MLSeq f g hf s`: the sequence `g_0 = y, …, g_s`, `r_0, …, r_{s-1}` with windows (PROOF_L4_L6.md, Part 0).
* `eps_xpowL`, `eps_stdMon`: `ε(x^i) = f^i`; `ε(S_k(u)) ≠ 0` and `deg ε(S_k(u)) = wt_k(u)`.
-/

open Polynomial

namespace AMS

variable {K : Type*} [Field K]

/-- `ε : L → K(z)`, `x ↦ f`, `y ↦ g` (B6's `evalL`). -/
noncomputable def eps (f g : K[X]) (hf : f ≠ 0) : LR K →ₐ[K] RatFunc K :=
  evalL (algebraMap K[X] (RatFunc K) f) (algebraMap K[X] (RatFunc K) g)
    (RatFunc.algebraMap_ne_zero hf)

/-- `m_k = deg ε(g_k) ∈ ℤ`. -/
noncomputable def mOf (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) (k : ℕ) : ℤ :=
  RatFunc.intDegree (eps f g hf (G k))

/-- `a_k` of the sequence `G`. -/
noncomputable def aOf (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) : ℕ → ℕ :=
  aZ f.natDegree (mOf f g hf G)

/-- `dOf … (k + 1) = d_k` of the sequence `G`. -/
noncomputable def dOf (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) : ℕ → ℕ :=
  dZ f.natDegree (mOf f g hf G)

/-- `wt` of the sequence `G`. -/
noncomputable def wtOf (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) : ℕ → Mon → ℤ :=
  wt f.natDegree (aOf f g hf G) (mOf f g hf G)

/-- **MLSeq_s** (PROOF_L4_L6.md, Part 0, (S1)–(S5)): `g_0 = y, …, g_s` and `r_0, …, r_{s-1}`.
Values of `G` beyond `s`, and of `T`, `c` from `s` on, are junk. -/
structure MLSeq (f g : K[X]) (hf : f ≠ 0) (s : ℕ) where
  G : ℕ → LR K
  T : ℕ → Finset Mon
  c : ℕ → Mon → K
  G_zero : G 0 = yL
  G_succ : ∀ k < s, G (k + 1) = G k ^ aOf f g hf G k - stdComb G (aOf f g hf G) k (T k) (c k)
  T_lt : ∀ k < s, ∀ u ∈ T k, yd u < Dr (aOf f g hf G) (k + 1)
  eps_ne_zero : ∀ k ≤ s, eps f g hf (G k) ≠ 0
  not_dvd : ∀ k < s, ¬ ((dOf f g hf G (k + 1) : ℤ) ∣ mOf f g hf G (k + 1))
  win_up : ∀ k < s, ∀ u ∈ T k, c k u ≠ 0 →
    wtOf f g hf G k u ≤ (aOf f g hf G k : ℤ) * mOf f g hf G k
  win_low : ∀ k < s, ∀ u ∈ T k, c k u ≠ 0 → mOf f g hf G (k + 1) < wtOf f g hf G k u
  dec : ∀ k < s, mOf f g hf G (k + 1) < (aOf f g hf G k : ℤ) * mOf f g hf G k

namespace MLSeq

variable {f g : K[X]} {hf : f ≠ 0} {s : ℕ}

/-- `a_k`. -/
noncomputable abbrev a (S : MLSeq f g hf s) : ℕ → ℕ := aOf f g hf S.G
/-- `m_k`. -/
noncomputable abbrev m (S : MLSeq f g hf s) : ℕ → ℤ := mOf f g hf S.G
/-- `d (k + 1) = d_k`. -/
noncomputable abbrev d (S : MLSeq f g hf s) : ℕ → ℕ := dOf f g hf S.G
/-- `wt_k`. -/
noncomputable abbrev w (S : MLSeq f g hf s) : ℕ → Mon → ℤ := wtOf f g hf S.G
/-- `b_t = ε(P_s(t))`, the `f`-free basis elements at stage `s`. -/
noncomputable abbrev b (S : MLSeq f g hf s) (t : ℕ) : RatFunc K :=
  eps f g hf (stdProd S.G S.a s t)
/-- The candidate `P = g_s ^ a_s - r_s` for `r_s = ∑_{u ∈ T} c u • S_s(u)`. -/
noncomputable def next (S : MLSeq f g hf s) (T : Finset Mon) (c : Mon → K) : LR K :=
  S.G s ^ S.a s - stdComb S.G S.a s T c

end MLSeq

theorem intDegree_pow_aux {x : RatFunc K} (hx : x ≠ 0) (k : ℕ) :
    x ^ k ≠ 0 ∧ RatFunc.intDegree (x ^ k) = k * RatFunc.intDegree x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.1 hx, ?_⟩
    rw [RatFunc.intDegree_mul ih.1 hx, ih.2]
    push_cast
    ring

theorem intDegree_prod_aux {ι : Type*} (s : Finset ι) (F : ι → RatFunc K)
    (hF : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i) ≠ 0 ∧ RatFunc.intDegree (∏ i ∈ s, F i) = ∑ i ∈ s, RatFunc.intDegree (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hFa := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨mul_ne_zero hFa ih'.1, ?_⟩
    rw [RatFunc.intDegree_mul hFa ih'.1, ih'.2]

theorem zpow_alg_aux (f : K[X]) (hf : f ≠ 0) (i : ℤ) :
    algebraMap K[X] (RatFunc K) f ^ i ≠ 0 ∧
      RatFunc.intDegree (algebraMap K[X] (RatFunc K) f ^ i) = i * f.natDegree := by
  have h0 := RatFunc.algebraMap_ne_zero (K := K) hf
  have h1 : RatFunc.intDegree (algebraMap K[X] (RatFunc K) f) = f.natDegree :=
    RatFunc.intDegree_polynomial
  rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]
    refine ⟨(intDegree_pow_aux h0 k).1, ?_⟩
    rw [(intDegree_pow_aux h0 k).2, h1]
    try (push_cast; ring)
  · rw [zpow_neg, zpow_natCast]
    refine ⟨inv_ne_zero (intDegree_pow_aux h0 k).1, ?_⟩
    rw [RatFunc.intDegree_inv, (intDegree_pow_aux h0 k).2, h1]
    try (push_cast; ring)

/-- `ε(x^i) = σ(x^i)`: on Laurent monomials, `ε` is the substitution `x ↦ f`. -/
theorem eps_xpowL (f g : K[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) (i : ℤ) :
    eps f g hf (xpowL i) = AMS.substF f hn (RatFunc.X ^ i) := by
  unfold eps xpowL
  rw [evalL_single, map_zpow₀, substF_X]
  simp

/-- 1.6: `ε(S_k(u)) ≠ 0` and `deg ε(S_k(u)) = wt_k(u)`. -/
theorem eps_stdMon (f g : K[X]) (hf : f ≠ 0) (G : ℕ → LR K) (a : ℕ → ℕ) (k : ℕ) (u : Mon)
    (hG : ∀ l ≤ k, eps f g hf (G l) ≠ 0) :
    eps f g hf (stdMon G a k u) ≠ 0 ∧
      RatFunc.intDegree (eps f g hf (stdMon G a k u)) =
        wt f.natDegree a (fun l => RatFunc.intDegree (eps f g hf (G l))) k u := by
  have hx : eps f g hf (xpowL (xe u)) = algebraMap K[X] (RatFunc K) f ^ (xe u) := by
    unfold eps xpowL
    rw [evalL_single]
    simp
  have hz := zpow_alg_aux f hf (xe u)
  have hp : eps f g hf (stdProd G a k (yd u)) =
      ∏ l ∈ Finset.range (k + 1), eps f g hf (G l) ^ digit a l (yd u) := by
    unfold stdProd
    rw [map_prod]
    simp [map_pow]
  have hpn : ∀ l ∈ Finset.range (k + 1), eps f g hf (G l) ^ digit a l (yd u) ≠ 0 := fun l hl =>
    (intDegree_pow_aux (hG l (by have := Finset.mem_range.mp hl; omega)) _).1
  have hpr := intDegree_prod_aux _ _ hpn
  unfold stdMon
  rw [map_mul, hx, hp]
  refine ⟨mul_ne_zero hz.1 hpr.1, ?_⟩
  rw [RatFunc.intDegree_mul hz.1 hpr.1, hz.2, hpr.2]
  unfold wt
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro l hl
    rw [(intDegree_pow_aux (hG l (by have := Finset.mem_range.mp hl; omega)) _).2]

end AMS
