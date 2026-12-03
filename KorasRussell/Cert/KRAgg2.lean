-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB10
import KorasRussell.Cert.KRB11
import KorasRussell.Cert.KRB12
import KorasRussell.Cert.KRB13
import KorasRussell.Cert.KRB14
import KorasRussell.Cert.KRB15
import KorasRussell.Cert.KRB16
import KorasRussell.Cert.KRB17
import KorasRussell.Cert.KRB18

/-!
# Koras–Russell LINW: critical representatives, part 2

For each of the 66 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part2` lists the representatives.
-/

noncomputable section

namespace KRAgg2

theorem notCoord_mm0m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB10.crit_mm0m_mmm1

theorem notCoord_mm00_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB10.crit_mm00_mmm1

theorem notCoord_mm01_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB10.crit_mm01_mmm1

theorem notCoord_mm10_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB10.crit_mm10_mmm1

theorem notCoord_m0mm_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m0mm_mmm1

theorem notCoord_m0m0_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m0m0_mmm1

theorem notCoord_m0m1_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m0m1_mmm1

theorem notCoord_m00m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m00m_mmm1

theorem notCoord_m000_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m000_mmm1

theorem notCoord_m001_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB11.crit_m001_mmm1

theorem notCoord_m01m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB12.crit_m01m_mmm1

theorem notCoord_m010_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB12.crit_m010_mmm1

theorem notCoord_m011_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB12.crit_m011_mmm1

theorem notCoord_m1m0_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB13.crit_m1m0_mmm1

theorem notCoord_m10m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB13.crit_m10m_mmm1

theorem notCoord_m100_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB13.crit_m100_mmm1

theorem notCoord_m101_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB13.crit_m101_mmm1

theorem notCoord_m110_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB14.crit_m110_mmm1

theorem notCoord_0mmm_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB14.crit_0mmm_mmm1

theorem notCoord_0m0m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB14.crit_0m0m_mmm1

theorem notCoord_0m1m_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB15.crit_0m1m_mmm1

theorem notCoord_0m10_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 0] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB15.crit_0m10_mmm1

theorem notCoord_0m11_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB15.crit_0m11_mmm1

theorem notCoord_00mm_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_00mm_mmm1

theorem notCoord_mmmm_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_mmmm_mm0m

theorem notCoord_mmm0_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_mmm0_mm0m

theorem notCoord_mmm1_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_mmm1_mm0m

theorem notCoord_mm0m_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_mm0m_mm0m

theorem notCoord_mm00_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_mm00_mm0m

theorem notCoord_m0mm_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m0mm_mm0m

theorem notCoord_m0m0_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m0m0_mm0m

theorem notCoord_m0m1_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m0m1_mm0m

theorem notCoord_m00m_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m00m_mm0m

theorem notCoord_m000_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m000_mm0m

theorem notCoord_m001_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m001_mm0m

theorem notCoord_m1mm_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB16.crit_m1mm_mm0m

theorem notCoord_m1m0_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m1m0_mm0m

theorem notCoord_m1m1_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m1m1_mm0m

theorem notCoord_m100_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m100_mm0m

theorem notCoord_0mm1_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_0mm1_mm0m

theorem notCoord_0m01_mm0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![-1, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_0m01_mm0m

theorem notCoord_mmmm_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_mmmm_mm00

theorem notCoord_mmm0_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_mmm0_mm00

theorem notCoord_mm0m_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_mm0m_mm00

theorem notCoord_mm00_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_mm00_mm00

theorem notCoord_m0mm_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m0mm_mm00

theorem notCoord_m0m0_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m0m0_mm00

theorem notCoord_m0m1_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m0m1_mm00

theorem notCoord_m00m_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m00m_mm00

theorem notCoord_m000_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m000_mm00

theorem notCoord_m001_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m001_mm00

theorem notCoord_m1mm_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB17.crit_m1mm_mm00

theorem notCoord_m1m0_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m1m0_mm00

theorem notCoord_m1m1_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m1m1_mm00

theorem notCoord_m10m_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m10m_mm00

theorem notCoord_m101_mm00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m101_mm00

theorem notCoord_mmmm_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_mmmm_mm01

theorem notCoord_mmm0_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_mmm0_mm01

theorem notCoord_mmm1_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_mmm1_mm01

theorem notCoord_mm0m_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_mm0m_mm01

theorem notCoord_mm01_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_mm01_mm01

theorem notCoord_m0mm_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m0mm_mm01

theorem notCoord_m0m0_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m0m0_mm01

theorem notCoord_m0m1_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m0m1_mm01

theorem notCoord_m00m_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m00m_mm01

theorem notCoord_m000_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB18.crit_m000_mm01

/-- Representatives part2a. -/
def part2a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, 0, -1], ![-1, -1, -1, 1]),
  (![-1, -1, 0, 0], ![-1, -1, -1, 1]),
  (![-1, -1, 0, 1], ![-1, -1, -1, 1]),
  (![-1, -1, 1, 0], ![-1, -1, -1, 1]),
  (![-1, 0, -1, -1], ![-1, -1, -1, 1]),
  (![-1, 0, -1, 0], ![-1, -1, -1, 1]),
  (![-1, 0, -1, 1], ![-1, -1, -1, 1]),
  (![-1, 0, 0, -1], ![-1, -1, -1, 1]),
  (![-1, 0, 0, 0], ![-1, -1, -1, 1]),
  (![-1, 0, 0, 1], ![-1, -1, -1, 1]),
  (![-1, 0, 1, -1], ![-1, -1, -1, 1]),
  (![-1, 0, 1, 0], ![-1, -1, -1, 1]),
  (![-1, 0, 1, 1], ![-1, -1, -1, 1]),
  (![-1, 1, -1, 0], ![-1, -1, -1, 1]),
  (![-1, 1, 0, -1], ![-1, -1, -1, 1]),
  (![-1, 1, 0, 0], ![-1, -1, -1, 1]),
  (![-1, 1, 0, 1], ![-1, -1, -1, 1]),
  (![-1, 1, 1, 0], ![-1, -1, -1, 1]),
  (![0, -1, -1, -1], ![-1, -1, -1, 1]),
  (![0, -1, 0, -1], ![-1, -1, -1, 1]),
  (![0, -1, 1, -1], ![-1, -1, -1, 1]),
  (![0, -1, 1, 0], ![-1, -1, -1, 1]),
  (![0, -1, 1, 1], ![-1, -1, -1, 1]),
  (![0, 0, -1, -1], ![-1, -1, -1, 1]),
  (![-1, -1, -1, -1], ![-1, -1, 0, -1])]

theorem part2a_length : part2a.length = 25 := rfl

theorem part2a_not_coord :
    ∀ p ∈ part2a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part2a, List.forall_mem_cons]
  exact ⟨notCoord_mm0m_mmm1, notCoord_mm00_mmm1, notCoord_mm01_mmm1, notCoord_mm10_mmm1, notCoord_m0mm_mmm1, notCoord_m0m0_mmm1, notCoord_m0m1_mmm1, notCoord_m00m_mmm1, notCoord_m000_mmm1, notCoord_m001_mmm1, notCoord_m01m_mmm1, notCoord_m010_mmm1, notCoord_m011_mmm1, notCoord_m1m0_mmm1, notCoord_m10m_mmm1, notCoord_m100_mmm1, notCoord_m101_mmm1, notCoord_m110_mmm1, notCoord_0mmm_mmm1, notCoord_0m0m_mmm1, notCoord_0m1m_mmm1, notCoord_0m10_mmm1, notCoord_0m11_mmm1, notCoord_00mm_mmm1, notCoord_mmmm_mm0m, fun _ h => nomatch h⟩

/-- Representatives part2b. -/
def part2b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, 0], ![-1, -1, 0, -1]),
  (![-1, -1, -1, 1], ![-1, -1, 0, -1]),
  (![-1, -1, 0, -1], ![-1, -1, 0, -1]),
  (![-1, -1, 0, 0], ![-1, -1, 0, -1]),
  (![-1, 0, -1, -1], ![-1, -1, 0, -1]),
  (![-1, 0, -1, 0], ![-1, -1, 0, -1]),
  (![-1, 0, -1, 1], ![-1, -1, 0, -1]),
  (![-1, 0, 0, -1], ![-1, -1, 0, -1]),
  (![-1, 0, 0, 0], ![-1, -1, 0, -1]),
  (![-1, 0, 0, 1], ![-1, -1, 0, -1]),
  (![-1, 1, -1, -1], ![-1, -1, 0, -1]),
  (![-1, 1, -1, 0], ![-1, -1, 0, -1]),
  (![-1, 1, -1, 1], ![-1, -1, 0, -1]),
  (![-1, 1, 0, 0], ![-1, -1, 0, -1]),
  (![0, -1, -1, 1], ![-1, -1, 0, -1]),
  (![0, -1, 0, 1], ![-1, -1, 0, -1]),
  (![-1, -1, -1, -1], ![-1, -1, 0, 0]),
  (![-1, -1, -1, 0], ![-1, -1, 0, 0]),
  (![-1, -1, 0, -1], ![-1, -1, 0, 0]),
  (![-1, -1, 0, 0], ![-1, -1, 0, 0]),
  (![-1, 0, -1, -1], ![-1, -1, 0, 0]),
  (![-1, 0, -1, 0], ![-1, -1, 0, 0]),
  (![-1, 0, -1, 1], ![-1, -1, 0, 0]),
  (![-1, 0, 0, -1], ![-1, -1, 0, 0]),
  (![-1, 0, 0, 0], ![-1, -1, 0, 0])]

theorem part2b_length : part2b.length = 25 := rfl

theorem part2b_not_coord :
    ∀ p ∈ part2b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part2b, List.forall_mem_cons]
  exact ⟨notCoord_mmm0_mm0m, notCoord_mmm1_mm0m, notCoord_mm0m_mm0m, notCoord_mm00_mm0m, notCoord_m0mm_mm0m, notCoord_m0m0_mm0m, notCoord_m0m1_mm0m, notCoord_m00m_mm0m, notCoord_m000_mm0m, notCoord_m001_mm0m, notCoord_m1mm_mm0m, notCoord_m1m0_mm0m, notCoord_m1m1_mm0m, notCoord_m100_mm0m, notCoord_0mm1_mm0m, notCoord_0m01_mm0m, notCoord_mmmm_mm00, notCoord_mmm0_mm00, notCoord_mm0m_mm00, notCoord_mm00_mm00, notCoord_m0mm_mm00, notCoord_m0m0_mm00, notCoord_m0m1_mm00, notCoord_m00m_mm00, notCoord_m000_mm00, fun _ h => nomatch h⟩

/-- Representatives part2c. -/
def part2c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, 0, 0, 1], ![-1, -1, 0, 0]),
  (![-1, 1, -1, -1], ![-1, -1, 0, 0]),
  (![-1, 1, -1, 0], ![-1, -1, 0, 0]),
  (![-1, 1, -1, 1], ![-1, -1, 0, 0]),
  (![-1, 1, 0, -1], ![-1, -1, 0, 0]),
  (![-1, 1, 0, 1], ![-1, -1, 0, 0]),
  (![-1, -1, -1, -1], ![-1, -1, 0, 1]),
  (![-1, -1, -1, 0], ![-1, -1, 0, 1]),
  (![-1, -1, -1, 1], ![-1, -1, 0, 1]),
  (![-1, -1, 0, -1], ![-1, -1, 0, 1]),
  (![-1, -1, 0, 1], ![-1, -1, 0, 1]),
  (![-1, 0, -1, -1], ![-1, -1, 0, 1]),
  (![-1, 0, -1, 0], ![-1, -1, 0, 1]),
  (![-1, 0, -1, 1], ![-1, -1, 0, 1]),
  (![-1, 0, 0, -1], ![-1, -1, 0, 1]),
  (![-1, 0, 0, 0], ![-1, -1, 0, 1])]

theorem part2c_length : part2c.length = 16 := rfl

theorem part2c_not_coord :
    ∀ p ∈ part2c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part2c, List.forall_mem_cons]
  exact ⟨notCoord_m001_mm00, notCoord_m1mm_mm00, notCoord_m1m0_mm00, notCoord_m1m1_mm00, notCoord_m10m_mm00, notCoord_m101_mm00, notCoord_mmmm_mm01, notCoord_mmm0_mm01, notCoord_mmm1_mm01, notCoord_mm0m_mm01, notCoord_mm01_mm01, notCoord_m0mm_mm01, notCoord_m0m0_mm01, notCoord_m0m1_mm01, notCoord_m00m_mm01, notCoord_m000_mm01, fun _ h => nomatch h⟩

/-- The representatives of part 2. -/
def part2 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part2a ++ part2b ++ part2c

theorem part2_length : part2.length = 66 := rfl

theorem part2_not_coord :
    ∀ p ∈ part2, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part2, List.forall_mem_append, and_assoc]
  exact ⟨part2a_not_coord, part2b_not_coord, part2c_not_coord⟩

end KRAgg2
