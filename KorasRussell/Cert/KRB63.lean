-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRTools

/-!
# Koras–Russell LINW critical-point certificates, batch 63

Each theorem `crit_<l0>_<l1>` gives, for a census representative `(l0, l1)`, complex numbers
`x y z t w c` with `x + x²y + z² + t³ = 0`, `l0ᵢ + w·l1ᵢ = c·(∂R/∂Xᵢ)` for `i = x, y, z, t` and
`l1·(x, y, z, t) = 0`: the shape of `KorasRussell.LinwCrit l0 l1`. The point is `(x, …, c)(s)`
for a root `s` of an irreducible `P ∈ ℤ[s]` (a root exists by `KRTools.exists_root_horner`),
and each identity is `linear_combination Qᵢ(s) * hs`.
-/

namespace KRB63

open KRTools

/-- Class key [[0, 0, 0, 1], [0, 1, -1, 0]]: `l0 = [0, -1, -1, -1]`, `l1 = [0, 0, 0, -1]` (cert). -/
theorem crit_0mmm_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ (-1) + w * 0 = c * x ^ 2 ∧
      (-1) + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  obtain ⟨s, hs⟩ := exists_root_horner [0, 0] 4 (by norm_num) 1
  simp only [hornerC] at hs
  exact ⟨s * 2,
    s * (s * 1),
    s * (s * 2),
    0,
    (-1),
    s * 1,
    by linear_combination (s * 2) * hs,
    by linear_combination (s * (-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination ((-1)) * hs,
    by linear_combination (0) * hs,
    by linear_combination (0) * hs⟩

/-- Class key [[0, 0, 0, 1], [0, 0, 0, 0]]: `l0 = [0, 0, 0, -1]`, `l1 = [0, 0, 0, -1]` (origin). -/
theorem crit_000m_000m :
    ∃ x y z t w c : ℂ, x + x ^ 2 * y + z ^ 2 + t ^ 3 = 0 ∧
      0 + w * 0 = c * (1 + 2 * x * y) ∧ 0 + w * 0 = c * x ^ 2 ∧
      0 + w * 0 = c * (2 * z) ∧ (-1) + w * (-1) = c * (3 * t ^ 2) ∧
      0 * x + 0 * y + 0 * z + (-1) * t = 0 := by
  exact ⟨0, 0, 0, 0, (-1), 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end KRB63
