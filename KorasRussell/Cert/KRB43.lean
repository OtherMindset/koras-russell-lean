-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 43

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB43

open KRTools

/-- Class key [[1, -1, 0, 1], [0, 0, 0, 0]]: `l0 = [-1, 1, 0, -1]`, `l1 = [-1, 1, 0, -1]` (origin). -/
theorem crit_m10m_m10m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, -1, 0, 1], [0, 0, 0, 1]]: `l0 = [-1, 1, 0, 0]`, `l1 = [-1, 1, 0, -1]` (cert). -/
theorem crit_m100_m10m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 9, 0, 23, 0] 31 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * (4 + s * (s * ((23/2) + s * (s * (31/2))))),
    0,
    s * (3 + s * (s * ((23/2) + s * (s * (31/2))))),
    (-3/4) + s * (s * (3/4)),
    (-3/2) + s * (s * ((-23/4) + s * (s * (-31/4)))),
    by linear_combination (s * (1 + s * (s * (22 + s * (s * (101 + s * (s * ((713/4) + s * (s * (961/8)))))))))) * hs,
    by linear_combination ((5/4) + s * (s * ((23/4) + s * (s * (31/4))))) * hs,
    by linear_combination ((1/4)) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((3/4) + s * (s * (33 + s * (s * ((303/2) + s * (s * ((2139/8) + s * (s * (2883/16))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 1], [0, 1, -1, 1]]: `l0 = [0, -1, -1, -1]`, `l1 = [-1, 1, 0, -1]` (cert). -/
theorem crit_0mmm_m10m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [5984, 864, 10752, 16000, (-6144), (-14336), 0] 4096 (by norm_num) 837
  simp only [hornerC] at hs
  exact ⟨(-35641808/51787887) + s * ((24590924/17262629) + s * ((-15675632/17262629) + s * ((-195299968/51787887) + s * ((2460800/17262629) + s * ((131171840/51787887) + s * ((5248512/17262629) + s * (-35282944/51787887))))))),
    (-448363490/155363661) + s * ((10914610/17262629) + s * ((-191771012/51787887) + s * ((-1269895456/155363661) + s * ((88771136/51787887) + s * ((1058023040/155363661) + s * ((5184768/17262629) + s * (-290799616/155363661))))))),
    (2992/837) + s * ((16/31) + s * ((1792/279) + s * ((8000/837) + s * ((-1024/279) + s * ((-7168/837) + s * (s * (2048/837))))))),
    (-341438066/155363661) + s * ((-13676314/17262629) + s * ((-144744116/51787887) + s * ((-683995552/155363661) + s * ((81388736/51787887) + s * ((664507520/155363661) + s * ((-63744/17262629) + s * (-184950784/155363661))))))),
    (14219420/17262629) + s * ((-6710358/17262629) + s * ((13758144/17262629) + s * ((25207184/17262629) + s * ((-4473984/17262629) + s * ((-20238400/17262629) + s * ((-1133568/17262629) + s * (5543936/17262629))))))),
    s * 1,
    by linear_combination ((583058295949464584/4480462856157800821713) + s * ((-57101216118944407852/40324165705420207395417) + s * ((-498989929141714315496/120972497116260622186251) + s * ((7862799571017381016/40324165705420207395417) + s * ((-561857924266882872656/120972497116260622186251) + s * ((-1277877941351917461280/120972497116260622186251) + s * ((1215768566380975534528/120972497116260622186251) + s * ((2372504861815264064512/120972497116260622186251) + s * ((-59193628865708382208/13441388568473402465139) + s * ((-555942771989355898880/40324165705420207395417) + s * ((5452515716965789696/40324165705420207395417) + s * ((548209567736464801792/120972497116260622186251) + s * ((327844432646766592/1493487618719266940571) + s * (-75484223693010239488/120972497116260622186251)))))))))))))) * hs,
    by linear_combination ((-14219420/14448820473) + s * ((4182911750617/2681985239924769) + s * ((-599965187056/2681985239924769) + s * ((-29101620719840/8045955719774307) + s * ((-787610193440/2681985239924769) + s * ((18959581459648/8045955719774307) + s * ((112579585024/297998359991641) + s * (-5009895784448/8045955719774307)))))))) * hs,
    by linear_combination ((-1014403/4816273491) + s * ((425071408606/893995079974923) + s * ((100947622432/893995079974923) + s * ((-2053526598784/2681985239924769) + s * ((-129254833792/893995079974923) + s * ((1135555172288/2681985239924769) + s * ((30140454912/297998359991641) + s * (-303927279616/2681985239924769)))))))) * hs,
    by linear_combination ((-1/837)) * hs,
    by linear_combination ((-31482049/14448820473) + s * ((-1134533201906/893995079974923) + s * ((-5662024902584/2681985239924769) + s * ((-29229785851444/8045955719774307) + s * ((3176024281904/2681985239924769) + s * ((30780827810288/8045955719774307) + s * ((-1918864384/297998359991641) + s * (-8351267700736/8045955719774307)))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 1], [0, 1, 0, 1]]: `l0 = [0, -1, 0, -1]`, `l1 = [-1, 1, 0, -1]` (cert). -/
theorem crit_0m0m_m10m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [] 1 (by norm_num) 0
  simp only [hornerC] at hs
  exact ⟨1,
    0,
    0,
    (-1),
    (1/2),
    (-1/2),
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 2, -1, 1]]: `l0 = [-1, -1, -1, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_mmmm_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [864, 6948, 6048, 14418, 12960, 8964, 7776] 2187 (by norm_num) (-5)
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    (1/4) + s * (s * (3/4)),
    (-3/8) + s * ((-1531/256) + s * ((-9/2) + s * ((-3891/256) + s * ((-27/2) + s * ((-2745/256) + s * ((-81/8) + s * (-729/256))))))),
    (1531/1536) + s * ((9/16) + s * ((1297/512) + s * ((9/4) + s * ((915/512) + s * ((27/16) + s * (243/512)))))),
    (-1019/512) + s * ((-27/16) + s * ((-3891/512) + s * ((-27/4) + s * ((-2745/512) + s * ((-81/16) + s * (-729/512)))))),
    by linear_combination ((-1/512) + s * ((-539/16384) + s * ((-24531/524288) + s * ((-3192345/16777216) + s * ((-140733/524288) + s * ((-7920567/16777216) + s * ((-331317/524288) + s * ((-5571045/8388608) + s * ((-364905/524288) + s * ((-4601583/8388608) + s * ((-46899/131072) + s * ((-3514509/16777216) + s * ((-19683/262144) + s * (-177147/16777216)))))))))))))) * hs,
    by linear_combination ((1/768)) * hs,
    by linear_combination ((1/1536)) * hs,
    by linear_combination ((1/1024)) * hs,
    by linear_combination ((1051/32768) + s * ((22995/524288) + s * ((7597131/33554432) + s * ((86427/262144) + s * ((21485349/33554432) + s * ((463887/524288) + s * ((16153263/16777216) + s * ((544077/524288) + s * ((13804749/16777216) + s * ((140697/262144) + s * ((10543527/33554432) + s * ((59049/524288) + s * (531441/33554432))))))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 2, -1, 0]]: `l0 = [-1, -1, -1, 0]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_mmm0_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 64, 256] 192 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (8 + s * 8),
    s * (8 + s * 8),
    s * (s * (32 + s * 32)),
    0,
    s * (-1),
    1 + s * 3,
    by linear_combination (s * (8 + s * 8)) * hs,
    by linear_combination ((-2) + s * (-2)) * hs,
    by linear_combination ((-1) + s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 2, -1, -1]]: `l0 = [-1, -1, -1, 1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_mmm1_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [864, 7524, 6048, 16146, 12960, 10692, 7776] 2187 (by norm_num) 59
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    (1/4) + s * (s * (3/4)),
    (3/8) + s * ((1595/256) + s * ((9/2) + s * ((4275/256) + s * ((27/2) + s * ((3321/256) + s * ((81/8) + s * (729/256))))))),
    (1595/1536) + s * ((9/16) + s * ((1425/512) + s * ((9/4) + s * ((1107/512) + s * ((27/16) + s * (243/512)))))),
    (-1083/512) + s * ((-27/16) + s * ((-4275/512) + s * ((-27/4) + s * ((-3321/512) + s * ((-81/16) + s * (-729/512)))))),
    by linear_combination ((1/512) + s * ((539/16384) + s * ((25107/524288) + s * ((3490713/16777216) + s * ((147645/524288) + s * ((9141687/16777216) + s * ((360693/524288) + s * ((6549093/8388608) + s * ((416745/524288) + s * ((5230575/8388608) + s * ((54675/131072) + s * ((3794445/16777216) + s * ((19683/262144) + s * (177147/16777216)))))))))))))) * hs,
    by linear_combination ((1/768)) * hs,
    by linear_combination ((1/1536)) * hs,
    by linear_combination ((1/1024)) * hs,
    by linear_combination ((1051/32768) + s * ((23571/524288) + s * ((8393931/33554432) + s * ((90747/262144) + s * ((24853797/33554432) + s * ((505359/524288) + s * ((19087407/16777216) + s * ((621837/524288) + s * ((15691725/16777216) + s * ((164025/262144) + s * ((11383335/33554432) + s * ((59049/524288) + s * (531441/33554432))))))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 2, 0, 1]]: `l0 = [-1, -1, 0, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_mm0m_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, 108, 0] 189 (by norm_num) (-4)
  simp only [hornerC] at hs
  exact ⟨s * (2 + s * (s * ((-15/2) + s * (s * (-63/2))))),
    s * (2 + s * (s * ((-15/2) + s * (s * (-63/2))))),
    0,
    s * 1,
    (1/3) + s * (s * (3 + s * (s * (21/4)))),
    s * (s * ((-9) + s * (s * (-63/4)))),
    by linear_combination (s * ((-1/2) + s * (s * ((-3/8) + s * (s * ((135/8) + s * (s * ((-189/8) + s * (s * (-1323/8)))))))))) * hs,
    by linear_combination ((1/3) + s * (s * ((-3/2) + s * (s * ((-93/8) + s * (s * ((315/4) + s * (s * (1323/8))))))))) * hs,
    by linear_combination ((1/6) + s * (s * ((-3/4) + s * (s * ((-93/16) + s * (s * ((315/8) + s * (s * (1323/16))))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/4)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, 0, 0]]: `l0 = [-1, -1, 0, 0]`, `l1 = [-1, 1, 0, 0]` (origin). -/
theorem crit_mm00_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  exact ⟨0, 0, 0, 0, 1, (-2), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Class key [[1, -1, 0, 0], [0, 2, 0, -1]]: `l0 = [-1, -1, 0, 1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_mm01_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ (-1) + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, (-108), 0] 243 (by norm_num) 4
  simp only [hornerC] at hs
  exact ⟨s * (2 + s * (s * ((9/2) + s * (s * (-81/2))))),
    s * (2 + s * (s * ((9/2) + s * (s * (-81/2))))),
    0,
    s * 1,
    (1/3) + s * (s * ((-3) + s * (s * (27/4)))),
    s * (s * (9 + s * (s * (-81/4)))),
    by linear_combination (s * ((1/2) + s * (s * ((27/8) + s * (s * ((135/8) + s * (s * ((-243/8) + s * (s * (-2187/8)))))))))) * hs,
    by linear_combination ((-1/3) + s * (s * ((-3/2) + s * (s * ((-189/8) + s * (s * ((-243/4) + s * (s * (2187/8))))))))) * hs,
    by linear_combination ((-1/6) + s * (s * ((-3/4) + s * (s * ((-189/16) + s * (s * ((-243/8) + s * (s * (2187/16))))))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((1/4)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, -1, 1]]: `l0 = [-1, 0, -1, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m0mm_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [216, 612, 1512, 1890, 3240, 2916, 1944] 2187 (by norm_num) 11
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    (1/2) + s * (s * (3/2)),
    (-3/4) + s * ((-107/32) + s * ((-9) + s * ((-387/32) + s * ((-27) + s * ((-729/32) + s * ((-81/4) + s * (-729/32))))))),
    (11/192) + s * ((9/8) + s * ((129/64) + s * ((9/2) + s * ((243/64) + s * ((27/8) + s * (243/64)))))),
    (-75/64) + s * ((-27/8) + s * ((-387/64) + s * ((-27/2) + s * ((-729/64) + s * ((-81/8) + s * (-729/64)))))),
    by linear_combination ((-1/64) + s * ((-59/512) + s * ((-1635/4096) + s * ((-35289/32768) + s * ((-10701/4096) + s * ((-170775/32768) + s * ((-34101/4096) + s * ((-219429/16384) + s * ((-66825/4096) + s * ((-296703/16384) + s * ((-19683/1024) + s * ((-435213/32768) + s * ((-19683/2048) + s * (-177147/32768)))))))))))))) * hs,
    by linear_combination ((1/96)) * hs,
    by linear_combination ((1/192)) * hs,
    by linear_combination ((1/64)) * hs,
    by linear_combination ((91/1024) + s * ((1539/4096) + s * ((72747/65536) + s * ((6507/2048) + s * ((434565/65536) + s * ((46575/4096) + s * ((623295/32768) + s * ((96957/4096) + s * ((890109/32768) + s * ((59049/2048) + s * ((1305639/65536) + s * ((59049/4096) + s * (531441/65536))))))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, -1, 0]]: `l0 = [-1, 0, -1, 0]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m0m0_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [16, 112, 256] 192 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (4 + s * 8),
    s * (4 + s * 8),
    s * ((-8) + s * ((-32) + s * (-32))),
    0,
    s * 1,
    (-1) + s * (-3),
    by linear_combination (s * (4 + s * 8)) * hs,
    by linear_combination (s * 2) * hs,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, -1, -1]]: `l0 = [-1, 0, -1, 1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m0m1_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [216, 900, 1512, 2754, 3240, 3780, 1944] 2187 (by norm_num) 43
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    (1/2) + s * (s * (3/2)),
    (3/4) + s * ((139/32) + s * (9 + s * ((579/32) + s * (27 + s * ((1017/32) + s * ((81/4) + s * (729/32))))))),
    (43/192) + s * ((9/8) + s * ((193/64) + s * ((9/2) + s * ((339/64) + s * ((27/8) + s * (243/64)))))),
    (-107/64) + s * ((-27/8) + s * ((-579/64) + s * ((-27/2) + s * ((-1017/64) + s * ((-81/8) + s * (-729/64)))))),
    by linear_combination ((1/64) + s * ((59/512) + s * ((1923/4096) + s * ((46233/32768) + s * ((14157/4096) + s * ((228375/32768) + s * ((48789/4096) + s * ((293733/16384) + s * ((92745/4096) + s * ((403839/16384) + s * ((23571/1024) + s * ((575181/32768) + s * ((19683/2048) + s * (177147/32768)))))))))))))) * hs,
    by linear_combination ((1/96)) * hs,
    by linear_combination ((1/192)) * hs,
    by linear_combination ((1/64)) * hs,
    by linear_combination ((91/1024) + s * ((1827/4096) + s * ((102507/65536) + s * ((8667/2048) + s * ((598149/65536) + s * ((67311/4096) + s * ((846207/32768) + s * ((135837/4096) + s * ((1211517/32768) + s * ((70713/2048) + s * ((1725543/65536) + s * ((59049/4096) + s * (531441/65536))))))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, 0, 1]]: `l0 = [-1, 0, 0, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m00m_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 18, 0] 27 (by norm_num) (-1)
  simp only [hornerC] at hs
  exact ⟨s * (-1),
    s * (-1),
    0,
    s * ((5/2) + s * (s * (9/2))),
    (-1/12) + s * (s * (3/4)),
    (-3/4) + s * (s * (-9/4)),
    by linear_combination (s * (1 + s * (s * ((27/8) + s * (s * (27/8)))))) * hs,
    by linear_combination ((1/6)) * hs,
    by linear_combination ((1/12)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1 + s * (s * ((63/16) + s * (s * (81/16))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 1, 0, -1]]: `l0 = [-1, 0, 0, 1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m001_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 0 + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ 1 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 36, 0, 81, 0] 54 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 1,
    s * 1,
    0,
    s * ((7/2) + s * (s * ((21/2) + s * (s * 9)))),
    (1/12) + s * (s * ((7/4) + s * (s * (3/2)))),
    (-5/4) + s * (s * ((-21/4) + s * (s * (-9/2)))),
    by linear_combination (s * (1 + s * (s * ((63/8) + s * (s * ((171/8) + s * (s * (27 + s * (s * (27/2)))))))))) * hs,
    by linear_combination ((1/6)) * hs,
    by linear_combination ((1/12)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (1 + s * (s * ((159/16) + s * (s * ((477/16) + s * (s * ((81/2) + s * (s * (81/4))))))))) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 0, 1, -1]]: `l0 = [-1, 1, -1, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m1mm_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, 0, 0, 432, 1944] 2187 (by norm_num) 64
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * ((-3/2) + s * (-27/8)))),
    s * (s * (s * ((-3/2) + s * (-27/8)))),
    s * (s * (3/2)),
    s * 1,
    (-1) + s * (s * (s * (s * ((-3/4) + s * ((-27/8) + s * (-243/64)))))),
    s * (s * (s * (s * ((9/4) + s * ((81/8) + s * (729/64)))))),
    by linear_combination (s * (s * (s * ((-1/128) + s * (-9/512))))) * hs,
    by linear_combination (s * (s * (s * (s * ((-3/128) + s * ((-27/256) + s * (-243/2048))))))) * hs,
    by linear_combination (s * (s * (s * (s * ((-3/256) + s * ((-27/512) + s * (-243/4096))))))) * hs,
    by linear_combination ((-1/64)) * hs,
    by linear_combination ((-1/64)) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 0, 1, 0]]: `l0 = [-1, 1, -1, 0]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m1m0_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 1 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ 0 + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0] 192 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * (s * 8),
    s * (s * 8),
    s * (s * (s * (-32))),
    0,
    (-1) + s * 1,
    s * (-3),
    by linear_combination (s * (s * 8)) * hs,
    by linear_combination (s * 2) * hs,
    by linear_combination (s * 1) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[1, -1, 0, 0], [0, 0, 0, 1]]: `l0 = [-1, 1, 0, -1]`, `l1 = [-1, 1, 0, 0]` (cert). -/
theorem crit_m10m_m100 :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      (-1) + w * (-1) = c * (1 + 2 * x * y) ∧ 1 + w * 1 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * 0 = c * (3 * t ^ 2) ∧
      (-1) * x + 1 * y + 0 * z + 0 * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0, 0, 0, 0] 27 (by norm_num) 4
  simp only [hornerC] at hs
  exact ⟨s * (s * (s * (-3/2))),
    s * (s * (s * (-3/2))),
    0,
    s * 1,
    (-1) + s * (s * (s * (s * (-3/4)))),
    s * (s * (s * (s * (9/4)))),
    by linear_combination (s * (s * (s * (-1/8)))) * hs,
    by linear_combination (s * (s * (s * (s * (-3/8))))) * hs,
    by linear_combination (s * (s * (s * (s * (-3/16))))) * hs,
    by linear_combination (0) * hs,
    by linear_combination ((-1/4)) * hs,
    by linear_combination (0) * hs⟩

end KRB43
