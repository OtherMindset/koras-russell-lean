-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB32
import KorasRussell.Cert.KRB33
import KorasRussell.Cert.KRB34
import KorasRussell.Cert.KRB35
import KorasRussell.Cert.KRB36
import KorasRussell.Cert.KRB37
import KorasRussell.Cert.KRB38
import KorasRussell.Cert.KRB39
import KorasRussell.Cert.KRB40

/-!
# Koras–Russell LINW: critical representatives, part 5

For each of the 43 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part5` lists the representatives.
-/

noncomputable section

namespace KRAgg5

theorem notCoord_mm1m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_mm1m_m1m0

theorem notCoord_mm10_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_mm10_m1m0

theorem notCoord_mm11_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_mm11_m1m0

theorem notCoord_m0mm_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m0mm_m1m0

theorem notCoord_m0m1_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m0m1_m1m0

theorem notCoord_m00m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m00m_m1m0

theorem notCoord_m001_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m001_m1m0

theorem notCoord_m01m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m01m_m1m0

theorem notCoord_m010_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB32.crit_m010_m1m0

theorem notCoord_m011_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m011_m1m0

theorem notCoord_m1mm_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m1mm_m1m0

theorem notCoord_m1m0_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m1m0_m1m0

theorem notCoord_m10m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m10m_m1m0

theorem notCoord_m100_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m100_m1m0

theorem notCoord_m101_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m101_m1m0

theorem notCoord_m11m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m11m_m1m0

theorem notCoord_m111_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB33.crit_m111_m1m0

theorem notCoord_0mmm_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB34.crit_0mmm_m1m0

theorem notCoord_0mm0_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB34.crit_0mm0_m1m0

theorem notCoord_0mm1_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB34.crit_0mm1_m1m0

theorem notCoord_mmmm_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB34.crit_mmmm_m1m1

theorem notCoord_mmm0_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB35.crit_mmm0_m1m1

theorem notCoord_mmm1_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB35.crit_mmm1_m1m1

theorem notCoord_mm0m_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB35.crit_mm0m_m1m1

theorem notCoord_mm00_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB35.crit_mm00_m1m1

theorem notCoord_mm01_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB36.crit_mm01_m1m1

theorem notCoord_mm1m_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB36.crit_mm1m_m1m1

theorem notCoord_mm10_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB36.crit_mm10_m1m1

theorem notCoord_mm11_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB36.crit_mm11_m1m1

theorem notCoord_m0mm_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB37.crit_m0mm_m1m1

theorem notCoord_m00m_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB37.crit_m00m_m1m1

theorem notCoord_m01m_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB37.crit_m01m_m1m1

theorem notCoord_m010_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB38.crit_m010_m1m1

theorem notCoord_m011_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB38.crit_m011_m1m1

theorem notCoord_m1mm_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB38.crit_m1mm_m1m1

theorem notCoord_m1m1_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB38.crit_m1m1_m1m1

theorem notCoord_m10m_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB39.crit_m10m_m1m1

theorem notCoord_m100_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB39.crit_m100_m1m1

theorem notCoord_m101_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB39.crit_m101_m1m1

theorem notCoord_m110_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB39.crit_m110_m1m1

theorem notCoord_0mmm_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB40.crit_0mmm_m1m1

theorem notCoord_0mm0_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB40.crit_0mm0_m1m1

theorem notCoord_0mm1_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB40.crit_0mm1_m1m1

/-- Representatives part5a. -/
def part5a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, 1, -1], ![-1, 1, -1, 0]),
  (![-1, -1, 1, 0], ![-1, 1, -1, 0]),
  (![-1, -1, 1, 1], ![-1, 1, -1, 0]),
  (![-1, 0, -1, -1], ![-1, 1, -1, 0]),
  (![-1, 0, -1, 1], ![-1, 1, -1, 0]),
  (![-1, 0, 0, -1], ![-1, 1, -1, 0]),
  (![-1, 0, 0, 1], ![-1, 1, -1, 0]),
  (![-1, 0, 1, -1], ![-1, 1, -1, 0]),
  (![-1, 0, 1, 0], ![-1, 1, -1, 0]),
  (![-1, 0, 1, 1], ![-1, 1, -1, 0]),
  (![-1, 1, -1, -1], ![-1, 1, -1, 0]),
  (![-1, 1, -1, 0], ![-1, 1, -1, 0]),
  (![-1, 1, 0, -1], ![-1, 1, -1, 0]),
  (![-1, 1, 0, 0], ![-1, 1, -1, 0]),
  (![-1, 1, 0, 1], ![-1, 1, -1, 0]),
  (![-1, 1, 1, -1], ![-1, 1, -1, 0]),
  (![-1, 1, 1, 1], ![-1, 1, -1, 0]),
  (![0, -1, -1, -1], ![-1, 1, -1, 0]),
  (![0, -1, -1, 0], ![-1, 1, -1, 0]),
  (![0, -1, -1, 1], ![-1, 1, -1, 0]),
  (![-1, -1, -1, -1], ![-1, 1, -1, 1]),
  (![-1, -1, -1, 0], ![-1, 1, -1, 1]),
  (![-1, -1, -1, 1], ![-1, 1, -1, 1]),
  (![-1, -1, 0, -1], ![-1, 1, -1, 1]),
  (![-1, -1, 0, 0], ![-1, 1, -1, 1])]

theorem part5a_length : part5a.length = 25 := rfl

theorem part5a_not_coord :
    ∀ p ∈ part5a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part5a, List.forall_mem_cons]
  exact ⟨notCoord_mm1m_m1m0, notCoord_mm10_m1m0, notCoord_mm11_m1m0, notCoord_m0mm_m1m0, notCoord_m0m1_m1m0, notCoord_m00m_m1m0, notCoord_m001_m1m0, notCoord_m01m_m1m0, notCoord_m010_m1m0, notCoord_m011_m1m0, notCoord_m1mm_m1m0, notCoord_m1m0_m1m0, notCoord_m10m_m1m0, notCoord_m100_m1m0, notCoord_m101_m1m0, notCoord_m11m_m1m0, notCoord_m111_m1m0, notCoord_0mmm_m1m0, notCoord_0mm0_m1m0, notCoord_0mm1_m1m0, notCoord_mmmm_m1m1, notCoord_mmm0_m1m1, notCoord_mmm1_m1m1, notCoord_mm0m_m1m1, notCoord_mm00_m1m1, fun _ h => nomatch h⟩

/-- Representatives part5b. -/
def part5b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, 0, 1], ![-1, 1, -1, 1]),
  (![-1, -1, 1, -1], ![-1, 1, -1, 1]),
  (![-1, -1, 1, 0], ![-1, 1, -1, 1]),
  (![-1, -1, 1, 1], ![-1, 1, -1, 1]),
  (![-1, 0, -1, -1], ![-1, 1, -1, 1]),
  (![-1, 0, 0, -1], ![-1, 1, -1, 1]),
  (![-1, 0, 1, -1], ![-1, 1, -1, 1]),
  (![-1, 0, 1, 0], ![-1, 1, -1, 1]),
  (![-1, 0, 1, 1], ![-1, 1, -1, 1]),
  (![-1, 1, -1, -1], ![-1, 1, -1, 1]),
  (![-1, 1, -1, 1], ![-1, 1, -1, 1]),
  (![-1, 1, 0, -1], ![-1, 1, -1, 1]),
  (![-1, 1, 0, 0], ![-1, 1, -1, 1]),
  (![-1, 1, 0, 1], ![-1, 1, -1, 1]),
  (![-1, 1, 1, 0], ![-1, 1, -1, 1]),
  (![0, -1, -1, -1], ![-1, 1, -1, 1]),
  (![0, -1, -1, 0], ![-1, 1, -1, 1]),
  (![0, -1, -1, 1], ![-1, 1, -1, 1])]

theorem part5b_length : part5b.length = 18 := rfl

theorem part5b_not_coord :
    ∀ p ∈ part5b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part5b, List.forall_mem_cons]
  exact ⟨notCoord_mm01_m1m1, notCoord_mm1m_m1m1, notCoord_mm10_m1m1, notCoord_mm11_m1m1, notCoord_m0mm_m1m1, notCoord_m00m_m1m1, notCoord_m01m_m1m1, notCoord_m010_m1m1, notCoord_m011_m1m1, notCoord_m1mm_m1m1, notCoord_m1m1_m1m1, notCoord_m10m_m1m1, notCoord_m100_m1m1, notCoord_m101_m1m1, notCoord_m110_m1m1, notCoord_0mmm_m1m1, notCoord_0mm0_m1m1, notCoord_0mm1_m1m1, fun _ h => nomatch h⟩

/-- The representatives of part 5. -/
def part5 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part5a ++ part5b

theorem part5_length : part5.length = 43 := rfl

theorem part5_not_coord :
    ∀ p ∈ part5, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part5, List.forall_mem_append]
  exact ⟨part5a_not_coord, part5b_not_coord⟩

end KRAgg5
