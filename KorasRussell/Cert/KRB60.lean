-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 60

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB60

open KRTools

/-- Class key [[0, 1, 0, 1], [1, 0, -1, 1]]: `l0 = [-1, 0, -1, -1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_m0mm_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [16, (-64), (-96), 40, 64, 0, 128] 144 (by norm_num) 17
  simp only [hornerC] at hs
  exact ⟨(63/20) + s * ((21/20) + s * ((-91/10) + s * ((-61/10) + s * ((23/5) + s * ((-39/5) + s * ((-6/5) + s * (54/5))))))),
    s * 1,
    (-31/40) + s * ((39/20) + s * ((117/20) + s * ((-19/10) + s * ((-91/10) + s * ((-1/5) + s * ((-39/5) + s * (-54/5))))))),
    s * (-1),
    (-109/160) + s * ((507/160) + s * ((513/80) + s * ((-387/80) + s * ((-549/40) + s * ((-153/40) + s * ((-231/20) + s * (-351/20))))))),
    (-131/80) + s * ((-207/80) + s * ((-23/40) + s * ((157/40) + s * ((149/20) + s * ((133/20) + s * ((81/10) + s * (81/10))))))),
    by linear_combination ((353/1600) + s * ((13/50) + s * ((13/100) + s * ((-43/400) + s * ((333/400) + s * ((9/100) + s * ((-9/100) + s * (81/100)))))))) * hs,
    by linear_combination ((3/80) + s * ((579/800) + s * ((131/200) + s * ((139/160) + s * ((-3/25) + s * ((3/200) + s * (s * (-243/200)))))))) * hs,
    by linear_combination ((31867/32000) + s * ((32761/32000) + s * ((-53289/32000) + s * ((-154819/32000) + s * ((-14309/3200) + s * ((-50091/16000) + s * ((-601/250) + s * ((-333/400) + s * ((18093/2000) + s * ((16821/2000) + s * ((-6903/2000) + s * ((9639/2000) + s * ((729/1000) + s * (-6561/1000)))))))))))))) * hs,
    by linear_combination ((-333/1600) + s * ((537/1600) + s * ((91/160) + s * ((583/400) + s * ((399/400) + s * ((81/80) + s * (243/200))))))) * hs,
    by linear_combination ((-3/160) + s * (-27/160)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [1, 0, 0, 1]]: `l0 = [-1, 0, 0, -1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_m00m_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 8 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨1 + s * 2,
    s * (-2),
    0,
    s * 2,
    (-1) + s * (-3),
    s * 2,
    by linear_combination ((-1)) * hs,
    by linear_combination (1 + s * 2) * hs,
    by linear_combination ((-1) + s * (-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (s * (-3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [1, 0, -1, 2]]: `l0 = [-1, 1, -1, -1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_m1mm_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [32, (-112), (-144), 104, 128, (-192), (-64)] 144 (by norm_num) 33
  simp only [hornerC] at hs
  exact ⟨(88/65) + s * ((-2386/715) + s * ((-361/65) + s * ((1497/715) + s * ((5152/715) + s * ((-5944/715) + s * ((-1868/715) + s * (4284/715))))))),
    s * 1,
    (-227/260) + s * ((16/715) + s * ((86/65) + s * ((313/715) + s * ((-1597/715) + s * ((1344/715) + s * ((-232/715) + s * (36/715))))))),
    s * (-1),
    (-173/65) + s * ((-954/715) + s * ((2463/520) + s * ((13719/5720) + s * ((-5862/715) + s * ((1374/715) + s * ((8361/1430) + s * (-4293/1430))))))),
    (203/520) + s * ((7459/5720) + s * ((38/65) + s * ((-1786/715) + s * ((2333/1430) + s * ((2199/1430) + s * ((-1856/715) + s * (288/715))))))),
    by linear_combination ((47683/743600) + s * ((-55696/511225) + s * ((-96531/511225) + s * ((-1047/78650) + s * ((194152/511225) + s * ((-183839/511225) + s * ((-54493/511225) + s * (127449/511225)))))))) * hs,
    by linear_combination ((-241/5720) + s * ((-11411/371800) + s * ((-162563/1022450) + s * ((591017/2044900) + s * ((-161417/1022450) + s * ((-254513/2044900) + s * ((110288/511225) + s * (-17136/511225)))))))) * hs,
    by linear_combination ((269682/3020875) + s * ((-77574/6645925) + s * ((316702483/584841400) + s * ((-878442039/2924207000) + s * ((-455732509/584841400) + s * ((160344259/224939000) + s * ((4134055773/2924207000) + s * ((-6807050999/2924207000) + s * ((-239148113/731051750) + s * ((131115399/56234750) + s * ((-970734187/731051750) + s * ((-376745023/731051750) + s * ((50448384/73105175) + s * (-36705312/365525875)))))))))))))) * hs,
    by linear_combination ((-7173/743600) + s * ((636579/8179600) + s * ((-112821/1022450) + s * ((165949/2044900) + s * ((-45207/2044900) + s * ((1792/511225) + s * (-144/511225))))))) * hs,
    by linear_combination ((36/715) + s * (-6/715)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [1, 0, 0, 2]]: `l0 = [-1, 1, 0, -1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_m10m_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 7, 0, (-8), 0] 12 (by norm_num) (-2)
  simp only [hornerC] at hs
  exact ⟨s * ((10/3) + s * (s * ((-10/3) + s * (s * 8)))),
    s * (-1),
    0,
    s * 1,
    (-2) + s * (s * ((5/2) + s * (s * (-6)))),
    (1/3) + s * (s * ((2/3) + s * (s * 2))),
    by linear_combination (s * ((-5/3) + s * (s * ((8/9) + s * (s * (-16/3)))))) * hs,
    by linear_combination ((2/3) + s * (s * ((14/9) + s * (s * (8/3))))) * hs,
    by linear_combination ((-3/2) + s * (s * ((-58/27) + s * (s * ((-122/27) + s * (s * ((-16/9) + s * (s * (-32/3))))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [0, 0, 1, 0]]: `l0 = [0, -1, -1, -1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_0mmm_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, 0, 0, 0, 0] 1024 (by norm_num) (-27)
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (s * (s * (s * (-128/9)))))),
    s * (s * (4/3)),
    s * (s * (s * (s * (s * (s * (s * (-512/27))))))),
    s * (s * (-4/3)),
    (-1) + s * (s * (s * (s * (s * (-16/3))))),
    s * 1,
    by linear_combination (s * (s * (s * (s * (s * (s * (448/729))))))) * hs,
    by linear_combination (s * (1/27)) * hs,
    by linear_combination (s * (s * (s * (s * (s * (-16/81)))))) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [0, 0, 1, -1]]: `l0 = [0, -1, -1, 0]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_0mm0_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 16, (-24), 0, 0, 64] 144 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-8) + s * (12 + s * (s * (s * ((-32) + s * (-72))))))),
    s * (-1),
    s * ((-2) + s * ((3/2) + s * (s * (s * ((-8) + s * (-18)))))),
    s * 1,
    s * ((-9/16) + s * (s * (s * (3 + s * (27/4))))),
    s * (s * ((-4) + s * ((9/4) + s * (s * (s * ((-12) + s * (-27))))))),
    by linear_combination (s * (s * ((-4) + s * (7 + s * ((9/4) + s * (s * ((-16) + s * (-36)))))))) * hs,
    by linear_combination (s * (s * (4 + s * ((-9/4) + s * (s * (s * (12 + s * 27))))))) * hs,
    by linear_combination ((-1) + s * ((9/16) + s * (s * (16 + s * ((-36) + s * ((27/4) + s * (s * (112 + s * (144 + s * ((-243) + s * (s * (192 + s * (864 + s * 972))))))))))))) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * ((-3) + s * (-27/4)))))) * hs,
    by linear_combination (s * (9/16)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [0, 0, 1, -2]]: `l0 = [0, -1, -1, 1]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_0mm1_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 64, (-24), 0, 0, 256] 144 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-32) + s * (12 + s * (s * (s * ((-128) + s * (-72))))))),
    s * (-1),
    s * ((-4) + s * ((3/4) + s * (s * (s * ((-16) + s * (-9)))))),
    s * 1,
    1 + s * ((-9/32) + s * (s * (s * (6 + s * (27/8))))),
    s * (s * ((-8) + s * ((9/8) + s * (s * (s * ((-24) + s * (-27/2))))))),
    by linear_combination (s * (s * ((-16) + s * (7 + s * ((9/16) + s * (s * ((-64) + s * (-36)))))))) * hs,
    by linear_combination (s * (s * (8 + s * ((-9/8) + s * (s * (s * (24 + s * (27/2)))))))) * hs,
    by linear_combination ((-2) + s * ((9/32) + s * (s * (128 + s * ((-72) + s * ((27/8) + s * (s * (896 + s * (288 + s * ((-243/2) + s * (s * (1536 + s * (1728 + s * 486))))))))))))) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * ((-3) + s * (-27/16)))))) * hs,
    by linear_combination (s * (9/32)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 1], [0, 0, 0, 0]]: `l0 = [0, -1, 0, -1]`, `l1 = [0, -1, 0, -1]` (origin). -/
theorem crit_0m0m_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 1, 0, 1], [0, 0, 0, 1]]: `l0 = [0, -1, 0, 0]`, `l1 = [0, -1, 0, -1]` (cert). -/
theorem crit_0m00_0m0m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [2] 2 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨1 + s * 1,
    s * 1,
    0,
    s * (-1),
    (-3/4),
    (1/2) + s * 1,
    by linear_combination (1) * hs,
    by linear_combination ((-1/2) + s * (-1)) * hs,
    by linear_combination ((-3/4) + s * (-1/2)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/4) + s * (-3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [1, 0, -1, 1]]: `l0 = [-1, -1, -1, -1]`, `l1 = [0, -1, 0, 0]` (cert). -/
theorem crit_mmmm_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 3 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨(-1/4) + s * (-1/3),
    0,
    (1/2),
    s * 1,
    (-389/432) + s * (1/6),
    (-1),
    by linear_combination (s * (1/3)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [1, 0, -1, 0]]: `l0 = [-1, -1, -1, 0]`, `l1 = [0, -1, 0, 0]` (cert). -/
theorem crit_mmm0_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨(-1/4),
    0,
    (1/2),
    0,
    (-15/16),
    (-1),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [1, 0, -1, -1]]: `l0 = [-1, -1, -1, 1]`, `l1 = [0, -1, 0, 0]` (cert). -/
theorem crit_mmm1_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 3 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨(-1/4) + s * (1/3),
    0,
    (1/2),
    s * 1,
    (-421/432) + s * (-1/6),
    (-1),
    by linear_combination (s * (1/3)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [1, 0, 0, 1]]: `l0 = [-1, -1, 0, -1]`, `l1 = [0, -1, 0, 0]` (cert). -/
theorem crit_mm0m_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 27 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-1),
    0,
    0,
    s * 3,
    (-26/27),
    (-1),
    by linear_combination (s * 1) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [1, 0, 0, 0]]: `l0 = [-1, -1, 0, 0]`, `l1 = [0, -1, 0, 0]` (origin). -/
theorem crit_mm00_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 1, 0, 0], [1, 0, 0, -1]]: `l0 = [-1, -1, 0, 1]`, `l1 = [0, -1, 0, 0]` (cert). -/
theorem crit_mm01_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 27 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    0,
    0,
    s * 3,
    (-28/27),
    (-1),
    by linear_combination (s * 1) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, 0], [0, 0, 0, 0]]: `l0 = [0, -1, 0, 0]`, `l1 = [0, -1, 0, 0]` (origin). -/
theorem crit_0m00_0m00 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 1, 0, -1], [1, 0, -1, 2]]: `l0 = [-1, -1, -1, -1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_mmmm_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [(-32), (-16), 16, 152, 128, 320, 448] 144 (by norm_num) (-31)
  simp only [hornerC] at hs
  exact ⟨(1624/1347) + s * ((1426/1347) + s * ((-175/449) + s * ((-2665/1347) + s * ((-5728/1347) + s * ((-10552/1347) + s * ((-17164/1347) + s * (-2028/449))))))),
    s * 1,
    (-2545/5388) + s * ((272/1347) + s * ((250/449) + s * ((151/1347) + s * ((3757/1347) + s * ((-320/1347) + s * ((2968/1347) + s * (588/449))))))),
    s * 1,
    (-171/449) + s * ((-206/449) + s * ((-3831/3592) + s * ((5107/3592) + s * ((-1330/449) + s * ((-550/449) + s * ((6835/898) + s * (3033/898))))))),
    (-4855/10776) + s * ((755/10776) + s * ((-1382/449) + s * ((-982/1347) + s * ((-2381/2694) + s * ((-5927/2694) + s * ((3392/1347) + s * (672/449))))))),
    by linear_combination ((-1337983/29030544) + s * ((-49552/1814409) + s * ((-1295/604803) + s * ((52283/3628818) + s * ((249256/1814409) + s * ((347521/1814409) + s * ((672259/1814409) + s * (28561/201601)))))))) * hs,
    by linear_combination ((191/10776) + s * ((-741449/14515272) + s * ((-98015/1209606) + s * ((-102945/806404) + s * ((-20143/3628818) + s * ((-116871/806404) + s * ((237232/1814409) + s * (18928/201601)))))))) * hs,
    by linear_combination ((-2817434/2444008923) + s * ((-115905674/2444008923) + s * ((-91271077/724150792) + s * ((-118320313/19552071384) + s * ((415054079/19552071384) + s * ((7145007575/19552071384) + s * ((20212380589/19552071384) + s * ((25633355129/19552071384) + s * ((5760967681/4888017846) + s * ((2543979637/4888017846) + s * ((1095667835/4888017846) + s * ((-4269557233/4888017846) + s * ((-242624512/271556547) + s * (-19192992/90518849)))))))))))))) * hs,
    by linear_combination ((1335049/29030544) + s * ((-536831/9676848) + s * ((45181/403202) + s * ((-594589/7257636) + s * ((120701/2419212) + s * ((-12544/1814409) + s * (-5488/201601))))))) * hs,
    by linear_combination ((20/449) + s * (-14/449)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, -1, 1]]: `l0 = [-1, -1, -1, 0]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_mmm0_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [(-16), 32, 64, 88, 64, 128, 256] 144 (by norm_num) (-15)
  simp only [hornerC] at hs
  exact ⟨(7/12) + s * ((-5/72) + s * ((-13/6) + s * ((-23/36) + s * ((-5/3) + s * ((-79/18) + s * ((-62/9) + s * (-5))))))),
    s * 1,
    (-1/48) + s * ((1/36) + s * ((25/24) + s * ((1/18) + s * ((29/12) + s * ((5/9) + s * ((1/18) + s * 2)))))),
    s * 1,
    (-5/4) + s * ((-61/192) + s * ((11/8) + s * ((209/96) + s * ((-5/4) + s * ((-71/48) + s * ((13/3) + s * (33/8))))))),
    (-19/24) + s * ((-95/288) + s * ((-17/12) + s * ((-41/144) + s * ((-2/3) + s * ((-205/72) + s * ((16/9) + s * (13/4))))))),
    by linear_combination ((-269/6912) + s * ((61/2592) + s * ((77/1728) + s * ((-119/5184) + s * ((115/1728) + s * ((169/1296) + s * ((16/81) + s * (25/144)))))))) * hs,
    by linear_combination ((1/72) + s * ((-85/864) + s * ((113/5184) + s * ((-739/10368) + s * ((-23/216) + s * ((-77/864) + s * ((43/1296) + s * (65/288)))))))) * hs,
    by linear_combination ((-359/10368) + s * ((1561/124416) + s * ((20009/186624) + s * ((-15025/1492992) + s * ((8507/93312) + s * ((182411/746496) + s * ((47677/93312) + s * ((8309/20736) + s * ((11377/46656) + s * ((19931/31104) + s * ((7285/23328) + s * ((-36089/93312) + s * ((-1115/1296) + s * (-325/576)))))))))))))) * hs,
    by linear_combination ((119/1728) + s * ((-1565/20736) + s * ((623/5184) + s * ((-89/1728) + s * ((-13/216) + s * ((563/5184) + s * (-13/144))))))) * hs,
    by linear_combination ((1/12) + s * (-13/192)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, -1, 0]]: `l0 = [-1, -1, -1, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_mmm1_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 16, (-48), 36, 16, (-24), 0] 4 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * ((-8/9) + s * ((16/9) + s * ((-2/9) + s * ((-10/9) + s * ((2/9) + s * (2/9)))))),
    (-2/3) + s * ((1/3) + s * (1/3)),
    s * ((16/27) + s * ((-16/9) + s * ((4/3) + s * ((16/27) + s * ((-8/9) + s * (s * (4/27))))))),
    (-2/3) + s * ((1/3) + s * (1/3)),
    (-1) + s * ((2/3) + s * ((-2/3) + s * ((-1/2) + s * ((1/3) + s * (1/6))))),
    s * (1/2),
    by linear_combination ((-8/729) + s * ((-4/243) + s * ((2/27) + s * ((-17/729) + s * ((-11/243) + s * ((1/81) + s * (7/729))))))) * hs,
    by linear_combination ((-1/27) + s * (-1/54)) * hs,
    by linear_combination (s * ((-2/81) + s * ((2/81) + s * ((1/54) + s * ((-1/81) + s * (-1/162)))))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

end KRB60
