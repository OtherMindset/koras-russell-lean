-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 61

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB61

open KRTools

/-- Class key [[0, 1, 0, -1], [1, 0, 0, 2]]: `l0 = [-1, -1, 0, -1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_mm0m_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-1), 0, 8, 0] 20 (by norm_num) (-2)
  simp only [hornerC] at hs
  exact ⟨s * ((6/5) + s * (s * ((-6/5) + s * (s * (-8))))),
    s * 1,
    0,
    s * 1,
    (2/5) + s * (s * ((-9/10) + s * (s * (-6)))),
    (-1/5) + s * (s * ((-14/5) + s * (s * (-2)))),
    by linear_combination (s * ((-3/5) + s * (s * ((-8/25) + s * (s * (16/5)))))) * hs,
    by linear_combination ((2/5) + s * (s * ((-46/25) + s * (s * (-8/5))))) * hs,
    by linear_combination ((7/10) + s * (s * ((-118/125) + s * (s * ((-182/125) + s * (s * ((208/25) + s * (s * (32/5))))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/10)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, 0, 1]]: `l0 = [-1, -1, 0, 0]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_mm00_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 2, 0, 4, 0] 8 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (s * (s * (-4))))),
    s * 1,
    0,
    s * 1,
    (-3/4) + s * (s * (s * (s * (-3)))),
    (-1/2) + s * (s * ((-2) + s * (s * (-2)))),
    by linear_combination (s * (s * (s * ((-1) + s * (s * 2))))) * hs,
    by linear_combination ((1/2) + s * (s * ((-1) + s * (s * (-2))))) * hs,
    by linear_combination ((1/4) + s * (s * ((1/2) + s * (s * ((-1) + s * (s * (2 + s * (s * 4)))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/4)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, 0, 0]]: `l0 = [-1, -1, 0, 1]`, `l1 = [0, -1, 0, 1]` (origin). -/
theorem crit_mm01_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 1, 0, -1], [1, 0, -1, -1]]: `l0 = [-1, 0, -1, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_m0m1_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [16, 32, 64, (-40), (-64), 128, 256] 144 (by norm_num) 17
  simp only [hornerC] at hs
  exact ⟨(65/12) + s * ((-29/24) + s * ((25/2) + s * ((79/12) + s * ((-59/3) + s * ((41/6) + s * ((118/3) + s * 39)))))),
    s * 1,
    (-197/48) + s * ((13/12) + s * ((-79/8) + s * ((-29/6) + s * ((209/12) + s * ((-7/3) + s * ((-167/6) + s * (-30))))))),
    s * 1,
    (-25/8) + s * ((59/64) + s * ((-51/8) + s * ((-73/32) + s * ((55/4) + s * ((1/16) + s * ((-20) + s * (-171/8))))))),
    (-41/24) + s * ((7/96) + s * ((-3/4) + s * ((-17/48) + s * ((7/3) + s * ((-91/24) + s * ((-26/3) + s * (-33/4))))))),
    by linear_combination ((3017/2304) + s * ((-29/288) + s * ((467/192) + s * ((1465/576) + s * ((-3191/576) + s * ((151/144) + s * ((79/9) + s * (169/16)))))))) * hs,
    by linear_combination ((1/24) + s * ((301/288) + s * ((-251/192) + s * ((817/384) + s * ((-157/72) + s * ((131/96) + s * ((181/144) + s * (143/32)))))))) * hs,
    by linear_combination ((10825/3456) + s * ((-61427/13824) + s * ((15859/1152) + s * ((-700727/55296) + s * ((6149/1728) + s * ((334067/27648) + s * ((29975/3456) + s * ((228299/6912) + s * ((47605/1728) + s * ((19409/3456) + s * ((-47807/864) + s * ((230161/3456) + s * ((5395/48) + s * (5577/64)))))))))))))) * hs,
    by linear_combination ((-509/576) + s * ((833/768) + s * ((-329/192) + s * ((1115/576) + s * ((-11/12) + s * ((-397/576) + s * (-55/16))))))) * hs,
    by linear_combination ((-1/8) + s * (11/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, 0, -1]]: `l0 = [-1, 0, 0, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_m001_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 2, 0, (-4), 0] 8 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (s * (s * 4)))),
    s * 1,
    0,
    s * 1,
    (-1/4) + s * (s * (s * (s * 3))),
    (-1/2) + s * (s * (2 + s * (s * (-2)))),
    by linear_combination (s * (s * (s * (1 + s * (s * 2))))) * hs,
    by linear_combination ((-1/2) + s * (s * ((-1) + s * (s * 2)))) * hs,
    by linear_combination ((1/4) + s * (s * ((-1/2) + s * (s * ((-1) + s * (s * ((-2) + s * (s * 4)))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/4)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, -1, -2]]: `l0 = [-1, 1, -1, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_m1m1_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [32, (-16), 16, (-104), (-128), 320, 448] 144 (by norm_num) 33
  simp only [hornerC] at hs
  exact ⟨(982/351) + s * ((-1688/1053) + s * ((1/9) + s * ((737/1053) + s * ((-136/13) + s * ((9584/1053) + s * ((27500/1053) + s * (1220/117))))))),
    s * 1,
    (-2653/1404) + s * ((506/1053) + s * ((-4/9) + s * ((-1103/1053) + s * ((107/13) + s * ((-1256/1053) + s * ((-14816/1053) + s * (-740/117))))))),
    s * 1,
    (-875/468) + s * ((829/1404) + s * ((-13/24) + s * ((-1067/2808) + s * ((153/13) + s * ((293/351) + s * ((-9419/702) + s * (-473/78))))))),
    (-2203/2808) + s * ((2069/8424) + s * ((25/9) + s * ((695/1053) + s * ((5/26) + s * ((-5729/2106) + s * ((-5500/1053) + s * (-244/117))))))),
    by linear_combination ((1141211/5913648) + s * ((-59377/1108809) + s * ((-24044/369603) + s * ((33911/170586) + s * ((-94424/123201) + s * ((321265/1108809) + s * ((1897075/1108809) + s * (93025/123201)))))))) * hs,
    by linear_combination ((-55/8424) + s * ((390049/2956824) + s * ((-738743/2217618) + s * ((-317999/4435236) + s * ((5347/739206) + s * ((144211/1478412) + s * ((635620/1108809) + s * (37210/123201)))))))) * hs,
    by linear_combination ((141689065/518922612) + s * ((-862706563/1556767836) + s * ((1587392063/9340607016) + s * ((980843737/9340607016) + s * ((-7967044739/9340607016) + s * ((26910970517/9340607016) + s * ((4843319075/9340607016) + s * ((-13084244099/3113535672) + s * ((-6848910935/2335151754) + s * ((-78653467/28829034) + s * ((5465050805/2335151754) + s * ((21876713345/2335151754) + s * ((899365700/129730653) + s * (22698100/14414517)))))))))))))) * hs,
    by linear_combination ((-710525/5913648) + s * ((2971339/17740944) + s * ((76691/1108809) + s * ((35317/1478412) + s * ((51869/1478412) + s * ((-328678/1108809) + s * (-22570/123201))))))) * hs,
    by linear_combination ((-37/1404) + s * (61/1404)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [1, 0, 0, -2]]: `l0 = [-1, 1, 0, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_m101_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, (-1), 0, (-8), 0] 20 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨s * ((-6/5) + s * (s * ((-6/5) + s * (s * 8)))),
    s * 1,
    0,
    s * 1,
    (-2/5) + s * (s * ((-9/10) + s * (s * 6))),
    (-1/5) + s * (s * ((14/5) + s * (s * (-2)))),
    by linear_combination (s * ((-3/5) + s * (s * ((8/25) + s * (s * (16/5)))))) * hs,
    by linear_combination ((-2/5) + s * (s * ((-46/25) + s * (s * (8/5))))) * hs,
    by linear_combination ((7/10) + s * (s * ((118/125) + s * (s * ((-182/125) + s * (s * ((-208/25) + s * (s * (32/5))))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/10)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [0, 0, 1, -2]]: `l0 = [0, -1, -1, -1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_0mmm_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, (-64), 24, 0, 0, 256] 144 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-32) + s * (12 + s * (s * (s * (128 + s * 72)))))),
    s * 1,
    s * (4 + s * ((-3/4) + s * (s * (s * ((-16) + s * (-9)))))),
    s * 1,
    1 + s * ((-9/32) + s * (s * (s * ((-6) + s * (-27/8))))),
    s * (s * ((-8) + s * ((9/8) + s * (s * (s * (24 + s * (27/2))))))),
    by linear_combination (s * (s * ((-16) + s * (7 + s * ((9/16) + s * (s * (64 + s * 36))))))) * hs,
    by linear_combination (s * (s * (8 + s * ((-9/8) + s * (s * (s * ((-24) + s * (-27/2)))))))) * hs,
    by linear_combination ((-2) + s * ((9/32) + s * (s * ((-128) + s * (72 + s * ((-27/8) + s * (s * (896 + s * (288 + s * ((-243/2) + s * (s * ((-1536) + s * ((-1728) + s * (-486)))))))))))))) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * (3 + s * (27/16)))))) * hs,
    by linear_combination (s * (-9/32)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [0, 0, 1, -1]]: `l0 = [0, -1, -1, 0]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_0mm0_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, (-16), 24, 0, 0, 64] 144 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * ((-8) + s * (12 + s * (s * (s * (32 + s * 72)))))),
    s * 1,
    s * (2 + s * ((-3/2) + s * (s * (s * ((-8) + s * (-18)))))),
    s * 1,
    s * ((-9/16) + s * (s * (s * ((-3) + s * (-27/4))))),
    s * (s * ((-4) + s * ((9/4) + s * (s * (s * (12 + s * 27)))))),
    by linear_combination (s * (s * ((-4) + s * (7 + s * ((9/4) + s * (s * (16 + s * 36))))))) * hs,
    by linear_combination (s * (s * (4 + s * ((-9/4) + s * (s * (s * ((-12) + s * (-27)))))))) * hs,
    by linear_combination ((-1) + s * ((9/16) + s * (s * ((-16) + s * (36 + s * ((-27/4) + s * (s * (112 + s * (144 + s * ((-243) + s * (s * ((-192) + s * ((-864) + s * (-972)))))))))))))) * hs,
    by linear_combination ((-1) + s * (s * (s * (s * (3 + s * (27/4)))))) * hs,
    by linear_combination (s * (-9/16)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [0, 0, 1, 0]]: `l0 = [0, -1, -1, 1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_0mm1_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, 0, 0, 0, 0] 4 (by norm_num) 27
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (s * (s * (s * (2/9)))))),
    s * (s * (1/3)),
    s * (s * (s * (s * (s * (s * (s * (4/27))))))),
    s * (s * (1/3)),
    (-1) + s * (s * (s * (s * (s * (1/6))))),
    s * (1/2),
    by linear_combination (s * (s * (s * (s * (s * (s * (7/729))))))) * hs,
    by linear_combination (s * (-1/54)) * hs,
    by linear_combination (s * (s * (s * (s * (s * (-1/162)))))) * hs,
    by linear_combination ((-1/27)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [0, 0, 0, 1]]: `l0 = [0, -1, 0, -1]`, `l1 = [0, -1, 0, 1]` (cert). -/
theorem crit_0m0m_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 2 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-1),
    s * 1,
    0,
    s * 1,
    (-1/2),
    (-1),
    by linear_combination (s * 1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((1/2)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/2)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 1, 0, -1], [0, 0, 0, 0]]: `l0 = [0, -1, 0, 1]`, `l1 = [0, -1, 0, 1]` (origin). -/
theorem crit_0m01_0m01 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * (-1) = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 1 = c * (3 * t ^ 2) ∧
      0 * x + (-1) * y + 0 * z + 1 * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 1, -1], [1, 1, 0, 0]]: `l0 = [-1, -1, -1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_mmmm_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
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

/-- Class key [[0, 0, 1, -1], [1, 1, 0, -1]]: `l0 = [-1, -1, -1, 0]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_mmm0_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    1,
    (-1),
    (-3),
    1,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-2)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, 1, 0, -2]]: `l0 = [-1, -1, -1, 1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_mmm1_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 1 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [(-4), (-40), 32, 118] 59 (by norm_num) 8
  simp only [hornerC] at hs
  exact ⟨1 + s * ((-1/4) + s * ((-43/8) + s * (s * (59/16)))),
    (43/16) + s * ((-37/8) + s * ((-33/4) + s * ((177/16) + s * (767/64)))),
    s * (-1),
    s * 1,
    (259/16) + s * ((-267/8) + s * ((-207/8) + s * ((1593/16) + s * (4779/64)))),
    (-793/64) + s * ((961/32) + s * ((493/32) + s * ((-5723/64) + s * (-16225/256)))),
    by linear_combination ((59/128) + s * ((-35/64) + s * ((-5833/2048) + s * ((12709/4096) + s * ((11505/2048) + s * ((-11269/2048) + s * ((-24367/8192) + s * (45253/16384)))))))) * hs,
    by linear_combination ((39931/4096) + s * ((-581053/16384) + s * ((-134643/16384) + s * ((4935047/32768) + s * ((-675609/16384) + s * ((-14293045/65536) + s * ((2078157/65536) + s * (12444575/131072)))))))) * hs,
    by linear_combination ((729/512) + s * ((-977/256) + s * ((-93315/8192) + s * ((425167/16384) + s * ((157943/8192) + s * ((-75461/2048) + s * ((-281961/32768) + s * (957275/65536)))))))) * hs,
    by linear_combination ((-275/128)) * hs,
    by linear_combination ((-243/128) + s * (825/256)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, 1, 0, 1]]: `l0 = [-1, -1, 0, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_mm0m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [11, 32, 50, 46] 23 (by norm_num) 2
  simp only [hornerC] at hs
  exact ⟨(5/2) + s * ((41/4) + s * ((73/4) + s * ((69/4) + s * (23/4)))),
    (67/16) + s * ((35/2) + s * ((279/8) + s * ((69/2) + s * (299/16)))),
    s * (-1),
    s * 1,
    (227/16) + s * ((249/4) + s * ((1197/8) + s * ((621/4) + s * (1863/16)))),
    (-505/64) + s * ((-619/16) + s * ((-3191/32) + s * ((-1679/16) + s * (-5221/64)))),
    by linear_combination ((1835/128) + s * ((22597/256) + s * ((8423/32) + s * ((121303/256) + s * ((69207/128) + s * ((99199/256) + s * ((10051/64) + s * (6877/256)))))))) * hs,
    by linear_combination ((176231/2048) + s * ((1300423/2048) + s * ((4677873/2048) + s * ((9791189/2048) + s * ((13450653/2048) + s * ((11857765/2048) + s * ((6451155/2048) + s * (1561079/2048)))))))) * hs,
    by linear_combination ((12369/512) + s * ((194791/1024) + s * ((165051/256) + s * ((1334665/1024) + s * ((852173/512) + s * ((1385957/1024) + s * ((39675/64) + s * (120083/1024)))))))) * hs,
    by linear_combination ((-227/32)) * hs,
    by linear_combination ((-243/32) + s * (681/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, 1, 0, 2]]: `l0 = [-1, -1, 1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_mm1m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      1 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [4] 1 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    2 + s * 1,
    1 + s * 1,
    (-1) + s * (-1),
    23 + s * 6,
    (-15) + s * (-4),
    by linear_combination (0) * hs,
    by linear_combination (14 + s * 8) * hs,
    by linear_combination ((-1) + s * 4) * hs,
    by linear_combination (8) * hs,
    by linear_combination (21 + s * 12) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, 0, 0, 0]]: `l0 = [-1, 0, -1, -1]`, `l1 = [0, 0, -1, -1]` (origin). -/
theorem crit_m0mm_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), (-1), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[0, 0, 1, -1], [1, 0, 0, 1]]: `l0 = [-1, 0, 0, -1]`, `l1 = [0, 0, -1, -1]` (cert, certified on the slice y = 0). -/
theorem crit_m00m_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨0,
    0,
    1,
    (-1),
    2,
    (-1),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 1, -1], [1, -1, 0, 0]]: `l0 = [-1, 1, -1, -1]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_m1mm_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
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

/-- Class key [[0, 0, 1, -1], [1, -1, 0, -1]]: `l0 = [-1, 1, -1, 0]`, `l1 = [0, 0, -1, -1]` (cert). -/
theorem crit_m1m0_00mm :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * 0 = c * (1 + 2 * x * y) ∧ 1 + w * 0 = c * x ^ 2 ∧
      (-1) + w * (-1) = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + (-1) * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    (-1),
    1,
    (-1),
    (-3),
    1,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

end KRB61
