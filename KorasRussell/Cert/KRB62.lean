-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 62

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB62

open KRTools

/-- Class key [[0, 0, 1, -1], [1, -1, 0, -2]]: `l0 = [-1, 1, -1, 1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_m1m1_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [4, (-40), 32, (-10)] 5 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨(-1) + s * ((-1/4) + s * ((11/8) + s * (s * (5/16)))),
    (43/16) + s * ((21/8) + s * ((-21/4) + s * ((15/16) + s * (-65/64)))),
    s * 1,
    s * (-1),
    (-227/16) + s * ((-219/8) + s * ((279/8) + s * ((-135/16) + s * (405/64)))),
    (665/64) + s * ((497/32) + s * ((-709/32) + s * ((325/64) + s * (-1055/256)))),
    by linear_combination ((27/128) + s * ((23/64) + s * ((-457/2048) + s * ((-1573/4096) + s * ((-335/2048) + s * ((-395/2048) + s * ((-175/8192) + s * (-325/16384)))))))) * hs,
    by linear_combination ((22763/4096) + s * ((233949/16384) + s * ((-3283/16384) + s * ((-286823/32768) + s * ((1975/16384) + s * ((-321355/65536) + s * ((5325/65536) + s * (-68575/131072)))))))) * hs,
    by linear_combination ((-601/512) + s * ((-513/256) + s * ((3459/8192) + s * ((21711/16384) + s * ((3625/8192) + s * ((1535/2048) + s * ((2025/32768) + s * (5275/65536)))))))) * hs,
    by linear_combination ((211/128)) * hs,
    by linear_combination ((243/128) + s * (633/256)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, -1, 0, 1]]: `l0 = [-1, 1, 0, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_m10m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [11, 32, 58, 62] 31 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨(-5/2) + s * ((-41/4) + s * ((-89/4) + s * ((-93/4) + s * (-31/4)))),
    (67/16) + s * ((33/2) + s * ((315/8) + s * ((93/2) + s * (403/16)))),
    s * (-1),
    s * 1,
    (-259/16) + s * ((-237/4) + s * ((-1233/8) + s * ((-837/4) + s * (-2511/16)))),
    (953/64) + s * ((839/16) + s * ((4163/32) + s * ((2759/16) + s * (8029/64)))),
    by linear_combination ((1515/128) + s * ((22693/256) + s * ((9959/32) + s * ((167143/256) + s * ((109399/128) + s * ((172639/256) + s * ((18259/64) + s * (12493/256)))))))) * hs,
    by linear_combination ((302983/2048) + s * ((1971063/2048) + s * ((7007761/2048) + s * ((15838421/2048) + s * ((24179597/2048) + s * ((23809829/2048) + s * ((13656771/2048) + s * (3235687/2048)))))))) * hs,
    by linear_combination ((-23569/512) + s * ((-299271/1024) + s * ((-260307/256) + s * ((-2254713/1024) + s * ((-1602173/512) + s * ((-2838949/1024) + s * ((-83607/64) + s * (-248899/1024)))))))) * hs,
    by linear_combination ((259/32)) * hs,
    by linear_combination ((243/32) + s * (-777/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, -1, 0, 2]]: `l0 = [-1, 1, 1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_m11m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [28, 56, 104, 118] 59 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨(-2/3) + s * ((-23/12) + s * ((-37/8) + s * ((-59/12) + s * (-59/48)))),
    (113/48) + s * ((103/24) + s * ((95/8) + s * ((767/48) + s * (1829/192)))),
    s * (-1),
    s * 1,
    (-259/16) + s * ((-219/8) + s * ((-261/4) + s * ((-1593/16) + s * (-4779/64)))),
    (1049/64) + s * ((881/32) + s * ((991/16) + s * ((5723/64) + s * (16225/256)))),
    by linear_combination ((41/864) + s * ((2021/3456) + s * ((38603/18432) + s * ((506087/110592) + s * ((357127/55296) + s * ((47377/9216) + s * ((414239/221184) + s * (107911/442368)))))))) * hs,
    by linear_combination ((78469/18432) + s * ((3343363/147456) + s * ((10161409/147456) + s * ((39681281/294912) + s * ((7763987/36864) + s * ((130085383/589824) + s * ((75499409/589824) + s * (29675525/1179648)))))))) * hs,
    by linear_combination ((-905/1152) + s * ((-18505/4608) + s * ((-946825/73728) + s * ((-3701447/147456) + s * ((-2661431/73728) + s * ((-2298109/73728) + s * ((-3547139/294912) + s * (-957275/589824)))))))) * hs,
    by linear_combination ((275/128)) * hs,
    by linear_combination ((243/128) + s * (-825/256)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 1, 0, 0]]: `l0 = [0, -1, -1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_0mmm_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨(-8/27),
    (27/16),
    (2/3),
    (-2/3),
    (227/16),
    (-729/64),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 1, 0, -1]]: `l0 = [0, -1, -1, 0]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_0mm0_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [3, 0, 4, 8] 4 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-2) + s * (-2))),
    (27/16) + s * ((-1/2) + s * ((1/4) + s * (3 + s * (9/4)))),
    s * (-1),
    s * 1,
    (243/16) + s * ((-3/2) + s * ((9/4) + s * (27 + s * (81/4)))),
    (-825/64) + s * ((9/8) + s * ((-43/16) + s * ((-89/4) + s * (-259/16)))),
    by linear_combination (s * (s * ((-1/2) + s * ((1/4) + s * (3 + s * (9/4)))))) * hs,
    by linear_combination ((825/128) + s * ((-2619/256) + s * ((-6865/256) + s * ((745/64) + s * ((-937/64) + s * ((-3981/64) + s * (-2331/64))))))) * hs,
    by linear_combination ((-1/2) + s * ((3/4) + s * ((-9/8) + s * ((43/16) + s * ((89/4) + s * (259/16)))))) * hs,
    by linear_combination ((-259/32)) * hs,
    by linear_combination ((-243/32) + s * (777/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 1, 0, -2]]: `l0 = [0, -1, -1, 1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_0mm1_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [3, 0, 8, (-16)] 8 (by norm_num) (-2)
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-2) + s * 2)),
    (27/16) + s * (1 + s * ((1/2) + s * ((-6) + s * (9/2)))),
    s * 1,
    s * (-1),
    (259/16) + s * (3 + s * ((9/2) + s * ((-54) + s * (81/2)))),
    (-921/64) + s * ((-9/4) + s * ((-59/8) + s * ((97/2) + s * (-275/8)))),
    by linear_combination (s * (s * ((1/2) + s * ((1/4) + s * ((-3) + s * (9/4)))))) * hs,
    by linear_combination ((-921/128) + s * ((-3051/256) + s * ((6913/256) + s * ((761/32) + s * ((1145/32) + s * ((-4317/32) + s * (2475/32))))))) * hs,
    by linear_combination ((1/2) + s * ((3/4) + s * ((9/8) + s * ((59/16) + s * ((-97/4) + s * (275/16)))))) * hs,
    by linear_combination ((275/32)) * hs,
    by linear_combination ((243/32) + s * (825/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 1, 0, 1]]: `l0 = [0, -1, 0, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_0m0m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨(-1) + s * 1,
    1 + s * 1,
    s * 1,
    s * (-1),
    8 + s * 12,
    (-6) + s * (-8),
    by linear_combination (0) * hs,
    by linear_combination (6 + s * 8) * hs,
    by linear_combination ((-5) + s * 4) * hs,
    by linear_combination (8) * hs,
    by linear_combination (9 + s * 12) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 1, 0, 2]]: `l0 = [0, -1, 1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_0m1m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [(-3), 0, 8, (-16)] 8 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-2) + s * 2)),
    (27/16) + s * ((-1) + s * ((-1/2) + s * (6 + s * (-9/2)))),
    s * 1,
    s * (-1),
    (227/16) + s * ((-3) + s * ((-9/2) + s * (54 + s * (-81/2)))),
    (-537/64) + s * ((9/4) + s * ((-5/8) + s * ((-65/2) + s * (211/8)))),
    by linear_combination (s * (s * ((-1/2) + s * ((-1/4) + s * (3 + s * (-9/4)))))) * hs,
    by linear_combination ((537/128) + s * ((1323/256) + s * ((-5185/256) + s * ((697/32) + s * ((313/32) + s * ((-2973/32) + s * (1899/32))))))) * hs,
    by linear_combination ((-1/2) + s * ((-3/4) + s * ((-9/8) + s * ((5/16) + s * ((65/4) + s * (-211/16)))))) * hs,
    by linear_combination ((-211/32)) * hs,
    by linear_combination ((-243/32) + s * (-633/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [0, 0, 0, 0]]: `l0 = [0, 0, -1, -1]`, `l1 = [0, 0, -1, -1]` (origin). -/
theorem crit_00mm_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 1, 0], [1, 1, 0, 1]]: `l0 = [-1, -1, -1, -1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_mmmm_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 18, 0] 23 (by norm_num) 3
  simp only [hornerC] at hs
  exact ⟨s * ((9/2) + s * (s * (23/2))),
    s * ((29/6) + s * (s * (23/2))),
    0,
    s * 1,
    (-1),
    2 + s * (s * (23/9)),
    by linear_combination (s * ((3/2) + s * (s * ((667/24) + s * (s * (529/8)))))) * hs,
    by linear_combination ((-1) + s * (s * ((-644/27) + s * (s * (-529/18))))) * hs,
    by linear_combination ((-1/3) + s * (s * ((-23/2) + s * (s * (-529/36))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [1, 1, 0, 0]]: `l0 = [-1, -1, -1, 0]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_mmm0_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    0,
    0,
    (-1),
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-2)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [1, 1, 0, -1]]: `l0 = [-1, -1, -1, 1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_mmm1_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-18), 0] 31 (by norm_num) 3
  simp only [hornerC] at hs
  exact ⟨s * ((9/2) + s * (s * (-31/2))),
    s * ((25/6) + s * (s * (-31/2))),
    0,
    s * 1,
    (-1),
    2 + s * (s * (-31/9)),
    by linear_combination (s * ((3/2) + s * (s * ((775/24) + s * (s * (-961/8)))))) * hs,
    by linear_combination ((-1) + s * (s * ((-806/27) + s * (s * (961/18))))) * hs,
    by linear_combination ((-1/3) + s * (s * ((-31/2) + s * (s * (961/36))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [1, 0, 0, 0]]: `l0 = [-1, 0, -1, 0]`, `l1 = [0, 0, -1, 0]` (origin). -/
theorem crit_m0m0_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 1, 0], [1, -1, 0, 1]]: `l0 = [-1, 1, -1, -1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_m1mm_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 18, 0] 31 (by norm_num) 3
  simp only [hornerC] at hs
  exact ⟨s * ((-9/2) + s * (s * (-31/2))),
    s * ((25/6) + s * (s * (31/2))),
    0,
    s * 1,
    (-1),
    2 + s * (s * (31/9)),
    by linear_combination (s * ((-3/2) + s * (s * ((775/24) + s * (s * (961/8)))))) * hs,
    by linear_combination ((-1) + s * (s * ((806/27) + s * (s * (961/18))))) * hs,
    by linear_combination ((1/3) + s * (s * ((-31/2) + s * (s * (-961/36))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [1, -1, 0, 0]]: `l0 = [-1, 1, -1, 0]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_m1m0_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    (-1),
    0,
    0,
    (-1),
    1,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [1, -1, 0, -1]]: `l0 = [-1, 1, -1, 1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_m1m1_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-18), 0] 23 (by norm_num) 3
  simp only [hornerC] at hs
  exact ⟨s * ((-9/2) + s * (s * (23/2))),
    s * ((29/6) + s * (s * (-23/2))),
    0,
    s * 1,
    (-1),
    2 + s * (s * (-23/9)),
    by linear_combination (s * ((-3/2) + s * (s * ((667/24) + s * (s * (-529/8)))))) * hs,
    by linear_combination ((-1) + s * (s * ((644/27) + s * (s * (-529/18))))) * hs,
    by linear_combination ((1/3) + s * (s * ((-23/2) + s * (s * (529/36))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/3)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [0, 1, 0, 1]]: `l0 = [0, -1, -1, -1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_0mmm_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0] 108 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (-54))),
    s * 1,
    0,
    s * 3,
    (-1),
    s * (s * (-4)),
    by linear_combination (s * (s * (s * 27))) * hs,
    by linear_combination (s * (s * (-4))) * hs,
    by linear_combination (1 + s * (s * (s * (s * 108)))) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [0, 1, 0, -1]]: `l0 = [0, -1, -1, 1]`, `l1 = [0, 0, -1, 0]` (cert). -/
theorem crit_0mm1_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0] 108 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * 54)),
    s * 1,
    0,
    s * (-3),
    (-1),
    s * (s * (-4)),
    by linear_combination (s * (s * (s * 27))) * hs,
    by linear_combination (s * (s * 4)) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * 108)))) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, 0], [0, 0, 0, 0]]: `l0 = [0, 0, -1, 0]`, `l1 = [0, 0, -1, 0]` (origin). -/
theorem crit_00m0_00m0 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 0, 1], [1, 1, -1, 0]]: `l0 = [-1, -1, -1, -1]`, `l1 = [0, 0, 0, -1]` (cert). -/
theorem crit_mmmm_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 4] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * (2 + s * 1),
    s * (s * 2),
    0,
    (-1),
    1 + s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination ((-2) + s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 0, 1], [1, 1, 0, 0]]: `l0 = [-1, -1, 0, -1]`, `l1 = [0, 0, 0, -1]` (cert). -/
theorem crit_mm0m_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    0,
    0,
    (-1),
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-2)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 0, 1], [1, 0, 0, 0]]: `l0 = [-1, 0, 0, -1]`, `l1 = [0, 0, 0, -1]` (origin). -/
theorem crit_m00m_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 0, 1], [1, -1, -1, 0]]: `l0 = [-1, 1, -1, -1]`, `l1 = [0, 0, 0, -1]` (cert). -/
theorem crit_m1mm_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 4] 4 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-2),
    s * (2 + s * 1),
    s * (s * (-2)),
    0,
    (-1),
    1 + s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (2 + s * 1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (1) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 0, 1], [1, -1, 0, 0]]: `l0 = [-1, 1, 0, -1]`, `l1 = [0, 0, 0, -1]` (cert). -/
theorem crit_m10m_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    (-1),
    0,
    0,
    (-1),
    1,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

end KRB62
