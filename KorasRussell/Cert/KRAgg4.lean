-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB23
import KorasRussell.Cert.KRB24
import KorasRussell.Cert.KRB25
import KorasRussell.Cert.KRB26
import KorasRussell.Cert.KRB27
import KorasRussell.Cert.KRB28
import KorasRussell.Cert.KRB29
import KorasRussell.Cert.KRB30
import KorasRussell.Cert.KRB31

/-!
# Koras–Russell LINW: critical representatives, part 4

For each of the 55 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part4` lists the representatives.
-/

noncomputable section

namespace KRAgg4

theorem notCoord_mmm0_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmm0_m00m

theorem notCoord_mmm1_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmm1_m00m

theorem notCoord_mm0m_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mm0m_m00m

theorem notCoord_mm00_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mm00_m00m

theorem notCoord_mm01_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mm01_m00m

theorem notCoord_m00m_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m00m_m00m

theorem notCoord_m000_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m000_m00m

theorem notCoord_m1m0_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m1m0_m00m

theorem notCoord_m1m1_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m1m1_m00m

theorem notCoord_m101_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m101_m00m

theorem notCoord_m0mm_m000 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 0, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m0mm_m000

theorem notCoord_m000_m000 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, 0, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m000_m000

theorem notCoord_mmmm_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmmm_m001

theorem notCoord_mmm0_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmm0_m001

theorem notCoord_mmm1_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmm1_m001

theorem notCoord_mm0m_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mm0m_m001

theorem notCoord_mm01_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mm01_m001

theorem notCoord_m00m_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m00m_m001

theorem notCoord_m001_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m001_m001

theorem notCoord_m1mm_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m1mm_m001

theorem notCoord_m1m0_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m1m0_m001

theorem notCoord_m10m_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m10m_m001

theorem notCoord_m100_m001 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 0, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_m100_m001

theorem notCoord_mmmm_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB23.crit_mmmm_m1mm

theorem notCoord_mmm0_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB24.crit_mmm0_m1mm

theorem notCoord_mmm1_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB24.crit_mmm1_m1mm

theorem notCoord_mm0m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB24.crit_mm0m_m1mm

theorem notCoord_mm00_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB24.crit_mm00_m1mm

theorem notCoord_mm01_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB25.crit_mm01_m1mm

theorem notCoord_mm1m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB25.crit_mm1m_m1mm

theorem notCoord_mm10_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB25.crit_mm10_m1mm

theorem notCoord_mm11_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB25.crit_mm11_m1mm

theorem notCoord_m0m1_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB26.crit_m0m1_m1mm

theorem notCoord_m001_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB26.crit_m001_m1mm

theorem notCoord_m01m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB26.crit_m01m_m1mm

theorem notCoord_m010_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB27.crit_m010_m1mm

theorem notCoord_m011_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB27.crit_m011_m1mm

theorem notCoord_m1mm_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB27.crit_m1mm_m1mm

theorem notCoord_m1m0_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB27.crit_m1m0_m1mm

theorem notCoord_m10m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB27.crit_m10m_m1mm

theorem notCoord_m100_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB28.crit_m100_m1mm

theorem notCoord_m101_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB28.crit_m101_m1mm

theorem notCoord_m110_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB28.crit_m110_m1mm

theorem notCoord_0mmm_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB29.crit_0mmm_m1mm

theorem notCoord_0mm0_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB29.crit_0mm0_m1mm

theorem notCoord_0mm1_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB30.crit_0mm1_m1mm

theorem notCoord_0m0m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB30.crit_0m0m_m1mm

theorem notCoord_0m1m_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB30.crit_0m1m_m1mm

theorem notCoord_00m1_m1mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, 1] ![-1, 1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_00m1_m1mm

theorem notCoord_mmmm_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mmmm_m1m0

theorem notCoord_mmm0_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mmm0_m1m0

theorem notCoord_mmm1_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mmm1_m1m0

theorem notCoord_mm0m_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mm0m_m1m0

theorem notCoord_mm00_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mm00_m1m0

theorem notCoord_mm01_m1m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB31.crit_mm01_m1m0

/-- Representatives part4a. -/
def part4a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, 0], ![-1, 0, 0, -1]),
  (![-1, -1, -1, 1], ![-1, 0, 0, -1]),
  (![-1, -1, 0, -1], ![-1, 0, 0, -1]),
  (![-1, -1, 0, 0], ![-1, 0, 0, -1]),
  (![-1, -1, 0, 1], ![-1, 0, 0, -1]),
  (![-1, 0, 0, -1], ![-1, 0, 0, -1]),
  (![-1, 0, 0, 0], ![-1, 0, 0, -1]),
  (![-1, 1, -1, 0], ![-1, 0, 0, -1]),
  (![-1, 1, -1, 1], ![-1, 0, 0, -1]),
  (![-1, 1, 0, 1], ![-1, 0, 0, -1]),
  (![-1, 0, -1, -1], ![-1, 0, 0, 0]),
  (![-1, 0, 0, 0], ![-1, 0, 0, 0]),
  (![-1, -1, -1, -1], ![-1, 0, 0, 1]),
  (![-1, -1, -1, 0], ![-1, 0, 0, 1]),
  (![-1, -1, -1, 1], ![-1, 0, 0, 1]),
  (![-1, -1, 0, -1], ![-1, 0, 0, 1]),
  (![-1, -1, 0, 1], ![-1, 0, 0, 1]),
  (![-1, 0, 0, -1], ![-1, 0, 0, 1]),
  (![-1, 0, 0, 1], ![-1, 0, 0, 1]),
  (![-1, 1, -1, -1], ![-1, 0, 0, 1]),
  (![-1, 1, -1, 0], ![-1, 0, 0, 1]),
  (![-1, 1, 0, -1], ![-1, 0, 0, 1]),
  (![-1, 1, 0, 0], ![-1, 0, 0, 1]),
  (![-1, -1, -1, -1], ![-1, 1, -1, -1]),
  (![-1, -1, -1, 0], ![-1, 1, -1, -1])]

theorem part4a_length : part4a.length = 25 := rfl

theorem part4a_not_coord :
    ∀ p ∈ part4a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part4a, List.forall_mem_cons]
  exact ⟨notCoord_mmm0_m00m, notCoord_mmm1_m00m, notCoord_mm0m_m00m, notCoord_mm00_m00m, notCoord_mm01_m00m, notCoord_m00m_m00m, notCoord_m000_m00m, notCoord_m1m0_m00m, notCoord_m1m1_m00m, notCoord_m101_m00m, notCoord_m0mm_m000, notCoord_m000_m000, notCoord_mmmm_m001, notCoord_mmm0_m001, notCoord_mmm1_m001, notCoord_mm0m_m001, notCoord_mm01_m001, notCoord_m00m_m001, notCoord_m001_m001, notCoord_m1mm_m001, notCoord_m1m0_m001, notCoord_m10m_m001, notCoord_m100_m001, notCoord_mmmm_m1mm, notCoord_mmm0_m1mm, fun _ h => nomatch h⟩

/-- Representatives part4b. -/
def part4b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, 1], ![-1, 1, -1, -1]),
  (![-1, -1, 0, -1], ![-1, 1, -1, -1]),
  (![-1, -1, 0, 0], ![-1, 1, -1, -1]),
  (![-1, -1, 0, 1], ![-1, 1, -1, -1]),
  (![-1, -1, 1, -1], ![-1, 1, -1, -1]),
  (![-1, -1, 1, 0], ![-1, 1, -1, -1]),
  (![-1, -1, 1, 1], ![-1, 1, -1, -1]),
  (![-1, 0, -1, 1], ![-1, 1, -1, -1]),
  (![-1, 0, 0, 1], ![-1, 1, -1, -1]),
  (![-1, 0, 1, -1], ![-1, 1, -1, -1]),
  (![-1, 0, 1, 0], ![-1, 1, -1, -1]),
  (![-1, 0, 1, 1], ![-1, 1, -1, -1]),
  (![-1, 1, -1, -1], ![-1, 1, -1, -1]),
  (![-1, 1, -1, 0], ![-1, 1, -1, -1]),
  (![-1, 1, 0, -1], ![-1, 1, -1, -1]),
  (![-1, 1, 0, 0], ![-1, 1, -1, -1]),
  (![-1, 1, 0, 1], ![-1, 1, -1, -1]),
  (![-1, 1, 1, 0], ![-1, 1, -1, -1]),
  (![0, -1, -1, -1], ![-1, 1, -1, -1]),
  (![0, -1, -1, 0], ![-1, 1, -1, -1]),
  (![0, -1, -1, 1], ![-1, 1, -1, -1]),
  (![0, -1, 0, -1], ![-1, 1, -1, -1]),
  (![0, -1, 1, -1], ![-1, 1, -1, -1]),
  (![0, 0, -1, 1], ![-1, 1, -1, -1]),
  (![-1, -1, -1, -1], ![-1, 1, -1, 0])]

theorem part4b_length : part4b.length = 25 := rfl

theorem part4b_not_coord :
    ∀ p ∈ part4b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part4b, List.forall_mem_cons]
  exact ⟨notCoord_mmm1_m1mm, notCoord_mm0m_m1mm, notCoord_mm00_m1mm, notCoord_mm01_m1mm, notCoord_mm1m_m1mm, notCoord_mm10_m1mm, notCoord_mm11_m1mm, notCoord_m0m1_m1mm, notCoord_m001_m1mm, notCoord_m01m_m1mm, notCoord_m010_m1mm, notCoord_m011_m1mm, notCoord_m1mm_m1mm, notCoord_m1m0_m1mm, notCoord_m10m_m1mm, notCoord_m100_m1mm, notCoord_m101_m1mm, notCoord_m110_m1mm, notCoord_0mmm_m1mm, notCoord_0mm0_m1mm, notCoord_0mm1_m1mm, notCoord_0m0m_m1mm, notCoord_0m1m_m1mm, notCoord_00m1_m1mm, notCoord_mmmm_m1m0, fun _ h => nomatch h⟩

/-- Representatives part4c. -/
def part4c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, 0], ![-1, 1, -1, 0]),
  (![-1, -1, -1, 1], ![-1, 1, -1, 0]),
  (![-1, -1, 0, -1], ![-1, 1, -1, 0]),
  (![-1, -1, 0, 0], ![-1, 1, -1, 0]),
  (![-1, -1, 0, 1], ![-1, 1, -1, 0])]

theorem part4c_length : part4c.length = 5 := rfl

theorem part4c_not_coord :
    ∀ p ∈ part4c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part4c, List.forall_mem_cons]
  exact ⟨notCoord_mmm0_m1m0, notCoord_mmm1_m1m0, notCoord_mm0m_m1m0, notCoord_mm00_m1m0, notCoord_mm01_m1m0, fun _ h => nomatch h⟩

/-- The representatives of part 4. -/
def part4 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part4a ++ part4b ++ part4c

theorem part4_length : part4.length = 55 := rfl

theorem part4_not_coord :
    ∀ p ∈ part4, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part4, List.forall_mem_append, and_assoc]
  exact ⟨part4a_not_coord, part4b_not_coord, part4c_not_coord⟩

end KRAgg4
