-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 23

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB23

open KRTools

/-- Class key [[1, 0, 0, 1], [0, 1, -1, -1]]: `l0 = [-1, -1, -1, 0]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_mmm0_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 4] 1 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * (3 + s * (1/4)),
    s * (s * (1/2)),
    s * (-1),
    3,
    2 + s * (1/2),
    by linear_combination (s * (1/2)) * hs,
    by linear_combination ((-3) + s * (-1/4)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((-3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, -1, -2]]: `l0 = [-1, -1, -1, 1]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_mmm1_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 6] 1 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * (4 + s * (1/4)),
    s * (s * (1/2)),
    s * (-1),
    4,
    3 + s * (1/2),
    by linear_combination (s * (1/2)) * hs,
    by linear_combination ((-4) + s * (-1/4)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((-3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, 0, 0]]: `l0 = [-1, -1, 0, -1]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_mm0m_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 2,
    0,
    s * (-1),
    2,
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-4)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, 0, -1]]: `l0 = [-1, -1, 0, 0]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_mm00_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 3,
    0,
    s * (-1),
    3,
    2,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-6)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, 0, -2]]: `l0 = [-1, -1, 0, 1]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_mm01_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 3 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 4,
    0,
    s * (-1),
    4,
    3,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-8)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 0, 0, 0]]: `l0 = [-1, 0, 0, -1]`, `l1 = [-1, 0, 0, -1]` (origin). -/
theorem crit_m00m_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, 0, 1], [0, 0, 0, 1]]: `l0 = [-1, 0, 0, 0]`, `l1 = [-1, 0, 0, -1]` (origin). -/
theorem crit_m000_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, 0, (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, 0, 1], [0, 1, -1, 1]]: `l0 = [-1, 1, -1, 0]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_m1m0_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * (2 + s * 1),
    s * (s * (-2)),
    s * (-2),
    (-3),
    s * (-1),
    by linear_combination (s * 2) * hs,
    by linear_combination (2 + s * 1) * hs,
    by linear_combination (1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (3) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, -1, 2]]: `l0 = [-1, 1, -1, 1]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_m1m1_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 4] 4 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-2),
    s * (s * 1),
    s * (s * (-2)),
    s * 2,
    (-2),
    1 + s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (1) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 1], [0, 1, 0, 2]]: `l0 = [-1, 1, 0, 1]`, `l1 = [-1, 0, 0, -1]` (cert). -/
theorem crit_m101_m00m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    0,
    0,
    (-1),
    (-2),
    1,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 0], [0, 0, 1, -1]]: `l0 = [-1, 0, -1, -1]`, `l1 = [-1, 0, 0, 0]` (cert, certified on the slice y = 0). -/
theorem crit_m0mm_m000 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨0,
    0,
    (8/27),
    (-4/9),
    (11/16),
    (-27/16),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, 0], [0, 0, 0, 0]]: `l0 = [-1, 0, 0, 0]`, `l1 = [-1, 0, 0, 0]` (origin). -/
theorem crit_m000_m000 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, 0, (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, 0, -1], [0, 1, -1, 2]]: `l0 = [-1, -1, -1, -1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_mmmm_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 4] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * (s * 1),
    s * (s * 2),
    s * 2,
    (-2),
    1 + s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, -1, 1]]: `l0 = [-1, -1, -1, 0]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_mmm0_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * ((-2) + s * 1),
    s * (s * 2),
    s * 2,
    (-3),
    s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (2 + s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, -1, 0]]: `l0 = [-1, -1, -1, 1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_mmm1_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-4)] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * ((-4) + s * 1),
    s * (s * 2),
    s * 2,
    (-4),
    (-1) + s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (4 + s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, 0, 2]]: `l0 = [-1, -1, 0, -1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_mm0m_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    0,
    0,
    s * 1,
    (-2),
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, 0, 0]]: `l0 = [-1, -1, 0, 1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_mm01_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    (-2),
    0,
    1,
    (-4),
    (-1),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 0, 0, 1]]: `l0 = [-1, 0, 0, -1]`, `l1 = [-1, 0, 0, 1]` (origin). -/
theorem crit_m00m_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  exact ⟨0, 0, 0, 0, 1, (-2), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, 0, -1], [0, 0, 0, 0]]: `l0 = [-1, 0, 0, 1]`, `l1 = [-1, 0, 0, 1]` (origin). -/
theorem crit_m001_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, 0, 0, -1], [0, 1, -1, -2]]: `l0 = [-1, 1, -1, -1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_m1mm_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-6)] 1 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * ((-4) + s * (1/4)),
    s * (s * (-1/2)),
    s * 1,
    4,
    3 + s * (-1/2),
    by linear_combination (s * (1/2)) * hs,
    by linear_combination ((-4) + s * (1/4)) * hs,
    by linear_combination ((1/2)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, -1, -1]]: `l0 = [-1, 1, -1, 0]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_m1m0_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-4)] 1 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * ((-3) + s * (1/4)),
    s * (s * (-1/2)),
    s * 1,
    3,
    2 + s * (-1/2),
    by linear_combination (s * (1/2)) * hs,
    by linear_combination ((-3) + s * (1/4)) * hs,
    by linear_combination ((1/2)) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination ((3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, 0, -2]]: `l0 = [-1, 1, 0, -1]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_m10m_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 3 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * (-4),
    0,
    s * 1,
    4,
    3,
    by linear_combination (s * (-1)) * hs,
    by linear_combination (8) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, 0, 0, -1], [0, 1, 0, -1]]: `l0 = [-1, 1, 0, 0]`, `l1 = [-1, 0, 0, 1]` (cert). -/
theorem crit_m100_m001 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      (-1) * x + 0 * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * (-3),
    0,
    s * 1,
    3,
    2,
    by linear_combination (s * (-1)) * hs,
    by linear_combination (6) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, -1, 1], [0, 1, 0, 0]]: `l0 = [-1, -1, -1, -1]`, `l1 = [-1, 1, -1, -1]` (cert). -/
theorem crit_mmmm_m1mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 6, 0, (-26), 30, (-89)] 18 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨(27/43) + s * ((-36/43) + s * (s * (2 + s * ((-1089/86) + s * ((615/43) + s * (-108/43)))))),
    (27/43) + s * ((-79/43) + s * ((3/2) + s * (2 + s * ((-1089/86) + s * ((615/43) + s * (-108/43)))))),
    s * (s * (3/2)),
    s * (-1),
    (3081783707/7489060729) + s * ((749135592/7489060729) + s * ((253310532/174164203) + s * ((-4041576/174164203) + s * ((8206779708/7489060729) + s * ((-11368993788/7489060729) + s * (2041789032/7489060729)))))),
    (6940060144/7489060729) + s * ((807064848/7489060729) + s * ((-1128897344/174164203) + s * ((1241805408/174164203) + s * ((-153735777518/7489060729) + s * ((20600355360/7489060729) + s * (2247406776/7489060729)))))),
    by linear_combination ((34803/79507) + s * ((-176643/159014) + s * ((53541/318028) + s * ((284873/79507) + s * ((-7247187/636056) + s * ((32238/1849) + s * ((2321325/636056) + s * ((-4327803/79507) + s * ((12155913/159014) + s * ((-3549474/79507) + s * ((849528/79507) + s * (-69984/79507)))))))))))) * hs,
    by linear_combination ((-21248135129186/13847273287921) + s * ((19521829166148/13847273287921) + s * ((104621881323496/13847273287921) + s * ((-317238150517464/13847273287921) + s * ((315736994495533/13847273287921) + s * ((5101082042070/322029611347) + s * ((-1451650961719059/13847273287921) + s * ((2369749878061326/13847273287921) + s * ((-1585854920697444/13847273287921) + s * ((345142662977736/13847273287921) + s * ((-7927719153408/13847273287921) + s * (-2912639181696/13847273287921)))))))))))) * hs,
    by linear_combination ((-6604179529327/13847273287921) + s * ((7144139177676/13847273287921) + s * ((43863599401971/13847273287921) + s * ((-104877712452528/13847273287921) + s * ((51178536919961/13847273287921) + s * ((4193446439373/322029611347) + s * ((-1465131355237815/27694546575842) + s * ((1184005192608351/13847273287921) + s * ((-792927460348722/13847273287921) + s * ((172571331488868/13847273287921) + s * ((-3963859576704/13847273287921) + s * (-1456319590848/13847273287921)))))))))))) * hs,
    by linear_combination ((-5285422218/7489060729) + s * (-374567796/7489060729)) * hs,
    by linear_combination ((-5285422218/7489060729) + s * (-374567796/7489060729)) * hs,
    by linear_combination (0) * hs⟩

end KRB23
