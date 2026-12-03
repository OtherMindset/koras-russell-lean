-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 21

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB21

open KRTools

/-- Class key [[1, 0, -1, 0], [0, 1, 0, -1]]: `l0 = [-1, -1, -1, 1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mmm1_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0] 108 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * 54)),
    (-1) + s * 1,
    s * (s * (s * (-54))),
    s * (-3),
    (-1) + s * 4,
    s * (s * (-4)),
    by linear_combination (s * (s * (s * 27))) * hs,
    by linear_combination (s * ((-4) + s * 4)) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * 108)))) * hs,
    by linear_combination (s * (-4)) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 1, 1]]: `l0 = [-1, -1, 0, -1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm0m_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 54, 0] 23 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * ((3/2) + s * (s * (23/54))),
    s * (-1),
    s * ((3/2) + s * (s * (23/18))),
    s * (4 + s * (s * (46/27))),
    2 + s * (s * (23/27)),
    by linear_combination (s * ((1/27) + s * (s * ((23/216) + s * (s * (529/5832)))))) * hs,
    by linear_combination ((-1/9) + s * (s * (-23/729))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/27) + s * (s * ((-23/54) + s * (s * (-529/2916))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 1, 0]]: `l0 = [-1, -1, 0, 0]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm00_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * 1,
    s * (-1),
    0,
    s * 2,
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-2)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 1, -1]]: `l0 = [-1, -1, 0, 1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm01_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 54, 0] 31 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * ((3/2) + s * (s * (31/54))),
    s * (-1),
    s * ((-3/2) + s * (s * (-31/18))),
    s * (4 + s * (s * (62/27))),
    2 + s * (s * (31/27)),
    by linear_combination (s * ((1/27) + s * (s * ((-31/216) + s * (s * (-961/5832)))))) * hs,
    by linear_combination ((-1/9) + s * (s * (-31/729))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27) + s * (s * ((-31/54) + s * (s * (-961/2916))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 2, 1]]: `l0 = [-1, -1, 1, -1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm1m_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 108, 0] 104 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * (3 + s * (s * (52/27))),
    s * (-1),
    s * (3 + s * (s * (52/9))),
    1 + s * (8 + s * (s * (208/27))),
    4 + s * (s * (104/27)),
    by linear_combination (s * ((1/27) + s * (s * ((26/27) + s * (s * (1352/729)))))) * hs,
    by linear_combination ((-2/9) + s * (s * (-104/729))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/27) + s * (s * ((-104/27) + s * (s * (-2704/729))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 2, 0]]: `l0 = [-1, -1, 1, 0]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm10_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * 2,
    s * (-1),
    0,
    1 + s * 4,
    2,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-4)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, 2, -1]]: `l0 = [-1, -1, 1, 1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_mm11_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 27, 0] 7 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * (1/2),
    (-1) + s * ((3/2) + s * (s * (7/27))),
    s * (-1/2),
    s * ((-3/2) + s * (s * (-7/9))),
    1 + s * (4 + s * (s * (28/27))),
    4 + s * (s * (28/27)),
    by linear_combination (s * ((1/54) + s * (s * ((-7/54) + s * (s * (-49/729)))))) * hs,
    by linear_combination ((-2/9) + s * (s * (-28/729))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27) + s * (s * ((-28/27) + s * (s * (-196/729))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 0, 0, 0]]: `l0 = [-1, 0, -1, 0]`, `l1 = [-1, 0, -1, 0]` (origin). -/
theorem crit_m0m0_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, -1, 0], [0, 0, 1, 0]]: `l0 = [-1, 0, 0, 0]`, `l1 = [-1, 0, -1, 0]` (origin). -/
theorem crit_m000_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, 0, (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -1, -1]]: `l0 = [-1, 1, 0, -1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m10m_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-54), 0] 31 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * ((-3/2) + s * (s * (31/54))),
    s * (-1),
    s * ((3/2) + s * (s * (-31/18))),
    s * (4 + s * (s * (-62/27))),
    2 + s * (s * (-31/27)),
    by linear_combination (s * ((1/27) + s * (s * ((31/216) + s * (s * (-961/5832)))))) * hs,
    by linear_combination ((-1/9) + s * (s * (31/729))) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/27) + s * (s * ((-31/54) + s * (s * (961/2916))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -1, 0]]: `l0 = [-1, 1, 0, 0]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m100_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    (-2),
    (-1),
    0,
    2,
    1,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -1, 1]]: `l0 = [-1, 1, 0, 1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m101_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-54), 0] 23 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * ((-3/2) + s * (s * (23/54))),
    s * (-1),
    s * ((-3/2) + s * (s * (23/18))),
    s * (4 + s * (s * (-46/27))),
    2 + s * (s * (-23/27)),
    by linear_combination (s * ((1/27) + s * (s * ((-23/216) + s * (s * (529/5832)))))) * hs,
    by linear_combination ((-1/9) + s * (s * (23/729))) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27) + s * (s * ((-23/54) + s * (s * (529/2916))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -2, -1]]: `l0 = [-1, 1, 1, -1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m11m_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-108), 0] 112 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (-1) + s * ((-3) + s * (s * (56/27))),
    s * (-1),
    s * (3 + s * (s * (-56/9))),
    1 + s * (8 + s * (s * (-224/27))),
    4 + s * (s * (-112/27)),
    by linear_combination (s * ((1/27) + s * (s * ((28/27) + s * (s * (-1568/729)))))) * hs,
    by linear_combination ((-2/9) + s * (s * (112/729))) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/27) + s * (s * ((-112/27) + s * (s * (3136/729))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -2, 0]]: `l0 = [-1, 1, 1, 0]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m110_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-1),
    (-1) + s * 2,
    s * 1,
    0,
    1 + s * (-4),
    2,
    by linear_combination (s * 1) * hs,
    by linear_combination (4) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, 0], [0, 1, -2, 1]]: `l0 = [-1, 1, 1, 1]`, `l1 = [-1, 0, -1, 0]` (cert). -/
theorem crit_m111_m0m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-108), 0] 104 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * (-1),
    (-1) + s * (3 + s * (s * (-52/27))),
    s * 1,
    s * (3 + s * (s * (-52/9))),
    1 + s * ((-8) + s * (s * (208/27))),
    4 + s * (s * (-104/27)),
    by linear_combination (s * ((-1/27) + s * (s * ((26/27) + s * (s * (-1352/729)))))) * hs,
    by linear_combination ((-2/9) + s * (s * (104/729))) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27) + s * (s * ((-104/27) + s * (s * (2704/729))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 0, 2]]: `l0 = [-1, -1, -1, -1]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mmmm_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [1, (-8), 4, (-16)] 8 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨(-2/3) + s * (1 + s * ((-4/3) + s * ((10/3) + s * (-4/3)))),
    (35/16) + s * (7 + s * ((3/4) + s * (10 + s * (-13/2)))),
    (2/3) + s * ((-2) + s * ((4/3) + s * ((-10/3) + s * (4/3)))),
    s * (-1),
    (-291/16) + s * ((-45) + s * ((-35/4) + s * ((-58) + s * (77/2)))),
    (-4339/192) + s * ((-215/4) + s * ((-707/48) + s * ((-413/6) + s * (1133/24)))),
    by linear_combination ((3/8) + s * ((-133/144) + s * ((49/18) + s * ((-211/36) + s * ((17/3) + s * ((-325/36) + s * ((59/9) + s * (-13/9)))))))) * hs,
    by linear_combination ((-60197/4608) + s * ((-15073/192) + s * ((-172841/2304) + s * ((-119467/384) + s * ((2417/16) + s * ((-82897/288) + s * ((103001/288) + s * (-14729/144)))))))) * hs,
    by linear_combination ((3907/864) + s * ((-9301/1728) + s * ((4235/216) + s * ((-17539/432) + s * ((1229/36) + s * ((-26341/432) + s * ((5051/108) + s * (-1133/108)))))))) * hs,
    by linear_combination ((3407/144) + s * ((47/36) + s * ((493/16) + s * (-1133/72)))) * hs,
    by linear_combination ((-307/32) + s * (-1133/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 0, 1]]: `l0 = [-1, -1, -1, 0]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mmm0_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [1, (-8), 0, (-8)] 4 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨(-4/3) + s * (2 + s * ((-2/3) + s * ((10/3) + s * (-4/3)))),
    (35/16) + s * ((15/2) + s * (2 + s * (5 + s * (-13/4)))),
    (4/3) + s * ((-3) + s * ((2/3) + s * ((-10/3) + s * (4/3)))),
    s * (-1),
    (-307/16) + s * ((-93/2) + s * ((-14) + s * ((-29) + s * (77/4)))),
    (-4627/192) + s * ((-471/8) + s * ((-115/6) + s * ((-437/12) + s * (1181/48)))),
    by linear_combination ((13/6) + s * ((-13/4) + s * ((31/9) + s * ((-427/36) + s * ((44/9) + s * ((-91/12) + s * ((59/9) + s * (-13/9)))))))) * hs,
    by linear_combination ((-113231/2304) + s * ((-529955/2304) + s * ((-437735/2304) + s * ((-432181/1152) + s * ((62129/576) + s * ((-6455/64) + s * ((108041/576) + s * (-15353/288)))))))) * hs,
    by linear_combination ((4519/216) + s * ((-9673/432) + s * ((1325/54) + s * ((-4307/48) + s * ((286/9) + s * ((-23201/432) + s * ((5291/108) + s * (-1181/108)))))))) * hs,
    by linear_combination ((11873/288) + s * ((1273/144) + s * ((1559/48) + s * (-1181/72)))) * hs,
    by linear_combination ((-307/32) + s * (-1181/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 0, 0]]: `l0 = [-1, -1, -1, 1]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mmm1_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨8,
    (-13/16),
    (-6),
    2,
    (-19/16),
    (-1/64),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 1, 2]]: `l0 = [-1, -1, 0, -1]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mm0m_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [63, 8, 106, 0] 23 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (40365/5872) + s * ((1323/2936) + s * ((4384/367) + s * ((-759/2936) + s * (14651/5872)))),
    (-135/367) + s * ((117/2936) + s * ((-2693/2936) + s * ((1311/2936) + s * (-759/2936)))),
    (-135/367) + s * ((3053/2936) + s * ((-2693/2936) + s * ((1311/2936) + s * (-759/2936)))),
    (-278045/5872) + s * ((6999/1468) + s * ((-230001/2936) + s * ((3105/1468) + s * (-99153/5872)))),
    (-3905/64) + s * ((43/8) + s * ((-3339/32) + s * ((23/8) + s * (-1449/64)))),
    by linear_combination ((528525/49430863) + s * ((284399549/3163575232) + s * ((746082531/25308601856) + s * ((-791001297/25308601856) + s * ((289513305/12654300928) + s * ((-142446843/12654300928) + s * ((98509851/25308601856) + s * (-19010673/25308601856)))))))) * hs,
    by linear_combination ((2521827/187904) + s * ((-197227/93952) + s * ((276951/11744) + s * ((-106421/93952) + s * (923013/187904))))) * hs,
    by linear_combination ((-1/8) + s * (63/64)) * hs,
    by linear_combination ((28915/93952) + s * ((-180147/93952) + s * ((88665/93952) + s * (-47817/93952)))) * hs,
    by linear_combination ((-203284281/68960768) + s * ((3328437477/551686144) + s * ((-2024267961/275843072) + s * ((3474159795/551686144) + s * ((-587452545/137921536) + s * ((1145227707/551686144) + s * ((-194977233/275843072) + s * (108879309/551686144)))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 1, 1]]: `l0 = [-1, -1, 0, 0]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mm00_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [12, 0, 36, 54] 27 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨s * (1 + s * (3/2)),
    (87/16) + s * ((-17/8) + s * ((111/16) + s * ((243/16) + s * (675/64)))),
    s * (s * (-3/2)),
    s * 1,
    (-615/16) + s * ((153/8) + s * ((-567/16) + s * ((-1539/16) + s * (-4131/64)))),
    (-3213/64) + s * ((819/32) + s * ((-3213/64) + s * ((-8289/64) + s * (-22113/256)))),
    by linear_combination (s * ((1/8) + s * ((87/128) + s * (225/256)))) * hs,
    by linear_combination ((5609/512) + s * ((189327/4096) + s * ((-36297/2048) + s * ((336771/4096) + s * ((665901/4096) + s * (1658475/16384)))))) * hs,
    by linear_combination ((-1/8) + s * ((3/16) + s * ((3069/512) + s * (7371/1024)))) * hs,
    by linear_combination ((615/128) + s * (-2457/256)) * hs,
    by linear_combination ((-615/128) + s * (2457/256)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, -1, -1], [0, 1, 1, 0]]: `l0 = [-1, -1, 0, 1]`, `l1 = [-1, 0, -1, 1]` (cert). -/
theorem crit_mm01_m0m1 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + (-1) * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [63, (-8), 82, 0] 31 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨s * 1,
    (16497/2480) + s * ((-2021/1240) + s * ((6173/620) + s * ((-33/40) + s * (317/80)))),
    (-81/155) + s * ((-1737/1240) + s * ((-1373/1240) + s * ((-21/40) + s * (-33/40)))),
    (-81/155) + s * ((-497/1240) + s * ((-1373/1240) + s * ((-21/40) + s * (-33/40)))),
    (-114113/2480) + s * ((9357/620) + s * ((-71049/1240) + s * ((81/20) + s * (-1683/80)))),
    (-4033/64) + s * ((145/8) + s * ((-2583/32) + s * ((31/8) + s * (-1953/64)))),
    by linear_combination ((242757/14895500) + s * ((33037237/238328000) + s * ((2336841/1906624000) + s * ((-8087517/381324800) + s * ((-1140723/30752000) + s * ((-1446093/30752000) + s * ((-68607/1984000) + s * (-35937/1984000)))))))) * hs,
    by linear_combination ((1071647/79360) + s * ((-226091/39680) + s * ((392991/19840) + s * ((-3347/1280) + s * (19971/2560))))) * hs,
    by linear_combination ((-1/8) + s * (63/64)) * hs,
    by linear_combination ((-98447/39680) + s * ((-81291/39680) + s * ((-1059/1280) + s * (-2079/1280)))) * hs,
    by linear_combination ((10169079/12300800) + s * ((336471549/98406400) + s * ((162402909/49203200) + s * ((661859667/98406400) + s * ((3648879/793600) + s * ((18679437/3174400) + s * ((117909/51200) + s * (205821/102400)))))))) * hs,
    by linear_combination (0) * hs⟩

end KRB21
