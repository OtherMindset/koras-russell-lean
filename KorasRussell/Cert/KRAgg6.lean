-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB41
import KorasRussell.Cert.KRB42
import KorasRussell.Cert.KRB43
import KorasRussell.Cert.KRB44
import KorasRussell.Cert.KRB45
import KorasRussell.Cert.KRB46
import KorasRussell.Cert.KRB47
import KorasRussell.Cert.KRB48
import KorasRussell.Cert.KRB49

/-!
# Koras–Russell LINW: critical representatives, part 6

For each of the 70 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part6` lists the representatives.
-/

noncomputable section

namespace KRAgg6

theorem notCoord_0m01_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB41.crit_0m01_m1m1

theorem notCoord_0m11_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB41.crit_0m11_m1m1

theorem notCoord_00mm_m1m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, -1] ![-1, 1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB41.crit_00mm_m1m1

theorem notCoord_mmmm_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB41.crit_mmmm_m10m

theorem notCoord_mmm0_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_mmm0_m10m

theorem notCoord_mmm1_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_mmm1_m10m

theorem notCoord_mm0m_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_mm0m_m10m

theorem notCoord_mm00_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_mm00_m10m

theorem notCoord_mm01_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_mm01_m10m

theorem notCoord_m0mm_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m0mm_m10m

theorem notCoord_m0m0_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m0m0_m10m

theorem notCoord_m0m1_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m0m1_m10m

theorem notCoord_m001_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m001_m10m

theorem notCoord_m1mm_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m1mm_m10m

theorem notCoord_m1m0_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m1m0_m10m

theorem notCoord_m1m1_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB42.crit_m1m1_m10m

theorem notCoord_m10m_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m10m_m10m

theorem notCoord_m100_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m100_m10m

theorem notCoord_0mmm_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_0mmm_m10m

theorem notCoord_0m0m_m10m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![-1, 1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_0m0m_m10m

theorem notCoord_mmmm_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mmmm_m100

theorem notCoord_mmm0_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mmm0_m100

theorem notCoord_mmm1_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mmm1_m100

theorem notCoord_mm0m_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mm0m_m100

theorem notCoord_mm00_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mm00_m100

theorem notCoord_mm01_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_mm01_m100

theorem notCoord_m0mm_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m0mm_m100

theorem notCoord_m0m0_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m0m0_m100

theorem notCoord_m0m1_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m0m1_m100

theorem notCoord_m00m_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m00m_m100

theorem notCoord_m001_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m001_m100

theorem notCoord_m1mm_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m1mm_m100

theorem notCoord_m1m0_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m1m0_m100

theorem notCoord_m10m_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB43.crit_m10m_m100

theorem notCoord_m100_m100 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m100_m100

theorem notCoord_mmmm_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mmmm_m101

theorem notCoord_mmm0_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mmm0_m101

theorem notCoord_mmm1_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mmm1_m101

theorem notCoord_mm0m_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mm0m_m101

theorem notCoord_mm00_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mm00_m101

theorem notCoord_mm01_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_mm01_m101

theorem notCoord_m0mm_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m0mm_m101

theorem notCoord_m0m0_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m0m0_m101

theorem notCoord_m0m1_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m0m1_m101

theorem notCoord_m00m_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m00m_m101

theorem notCoord_m1mm_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB44.crit_m1mm_m101

theorem notCoord_m1m0_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_m1m0_m101

theorem notCoord_m1m1_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_m1m1_m101

theorem notCoord_m10m_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_m10m_m101

theorem notCoord_m101_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_m101_m101

theorem notCoord_0mm1_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_0mm1_m101

theorem notCoord_0m01_m101 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![-1, 1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_0m01_m101

theorem notCoord_mmmm_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_mmmm_0mmm

theorem notCoord_mmm0_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_mmm0_0mmm

theorem notCoord_mmm1_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB45.crit_mmm1_0mmm

theorem notCoord_mm0m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB46.crit_mm0m_0mmm

theorem notCoord_mm00_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB46.crit_mm00_0mmm

theorem notCoord_mm01_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB46.crit_mm01_0mmm

theorem notCoord_mm1m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB46.crit_mm1m_0mmm

theorem notCoord_mm10_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB47.crit_mm10_0mmm

theorem notCoord_mm11_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB47.crit_mm11_0mmm

theorem notCoord_m0mm_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB47.crit_m0mm_0mmm

theorem notCoord_m0m0_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB47.crit_m0m0_0mmm

theorem notCoord_m0m1_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB48.crit_m0m1_0mmm

theorem notCoord_m00m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB48.crit_m00m_0mmm

theorem notCoord_m01m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB48.crit_m01m_0mmm

theorem notCoord_m1mm_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB48.crit_m1mm_0mmm

theorem notCoord_m1m0_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB49.crit_m1m0_0mmm

theorem notCoord_m1m1_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB49.crit_m1m1_0mmm

theorem notCoord_m10m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB49.crit_m10m_0mmm

/-- Representatives part6a. -/
def part6a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, 0, 1], ![-1, 1, -1, 1]),
  (![0, -1, 1, 1], ![-1, 1, -1, 1]),
  (![0, 0, -1, -1], ![-1, 1, -1, 1]),
  (![-1, -1, -1, -1], ![-1, 1, 0, -1]),
  (![-1, -1, -1, 0], ![-1, 1, 0, -1]),
  (![-1, -1, -1, 1], ![-1, 1, 0, -1]),
  (![-1, -1, 0, -1], ![-1, 1, 0, -1]),
  (![-1, -1, 0, 0], ![-1, 1, 0, -1]),
  (![-1, -1, 0, 1], ![-1, 1, 0, -1]),
  (![-1, 0, -1, -1], ![-1, 1, 0, -1]),
  (![-1, 0, -1, 0], ![-1, 1, 0, -1]),
  (![-1, 0, -1, 1], ![-1, 1, 0, -1]),
  (![-1, 0, 0, 1], ![-1, 1, 0, -1]),
  (![-1, 1, -1, -1], ![-1, 1, 0, -1]),
  (![-1, 1, -1, 0], ![-1, 1, 0, -1]),
  (![-1, 1, -1, 1], ![-1, 1, 0, -1]),
  (![-1, 1, 0, -1], ![-1, 1, 0, -1]),
  (![-1, 1, 0, 0], ![-1, 1, 0, -1]),
  (![0, -1, -1, -1], ![-1, 1, 0, -1]),
  (![0, -1, 0, -1], ![-1, 1, 0, -1]),
  (![-1, -1, -1, -1], ![-1, 1, 0, 0]),
  (![-1, -1, -1, 0], ![-1, 1, 0, 0]),
  (![-1, -1, -1, 1], ![-1, 1, 0, 0]),
  (![-1, -1, 0, -1], ![-1, 1, 0, 0]),
  (![-1, -1, 0, 0], ![-1, 1, 0, 0])]

theorem part6a_length : part6a.length = 25 := rfl

theorem part6a_not_coord :
    ∀ p ∈ part6a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part6a, List.forall_mem_cons]
  exact ⟨notCoord_0m01_m1m1, notCoord_0m11_m1m1, notCoord_00mm_m1m1, notCoord_mmmm_m10m, notCoord_mmm0_m10m, notCoord_mmm1_m10m, notCoord_mm0m_m10m, notCoord_mm00_m10m, notCoord_mm01_m10m, notCoord_m0mm_m10m, notCoord_m0m0_m10m, notCoord_m0m1_m10m, notCoord_m001_m10m, notCoord_m1mm_m10m, notCoord_m1m0_m10m, notCoord_m1m1_m10m, notCoord_m10m_m10m, notCoord_m100_m10m, notCoord_0mmm_m10m, notCoord_0m0m_m10m, notCoord_mmmm_m100, notCoord_mmm0_m100, notCoord_mmm1_m100, notCoord_mm0m_m100, notCoord_mm00_m100, fun _ h => nomatch h⟩

/-- Representatives part6b. -/
def part6b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, 0, 1], ![-1, 1, 0, 0]),
  (![-1, 0, -1, -1], ![-1, 1, 0, 0]),
  (![-1, 0, -1, 0], ![-1, 1, 0, 0]),
  (![-1, 0, -1, 1], ![-1, 1, 0, 0]),
  (![-1, 0, 0, -1], ![-1, 1, 0, 0]),
  (![-1, 0, 0, 1], ![-1, 1, 0, 0]),
  (![-1, 1, -1, -1], ![-1, 1, 0, 0]),
  (![-1, 1, -1, 0], ![-1, 1, 0, 0]),
  (![-1, 1, 0, -1], ![-1, 1, 0, 0]),
  (![-1, 1, 0, 0], ![-1, 1, 0, 0]),
  (![-1, -1, -1, -1], ![-1, 1, 0, 1]),
  (![-1, -1, -1, 0], ![-1, 1, 0, 1]),
  (![-1, -1, -1, 1], ![-1, 1, 0, 1]),
  (![-1, -1, 0, -1], ![-1, 1, 0, 1]),
  (![-1, -1, 0, 0], ![-1, 1, 0, 1]),
  (![-1, -1, 0, 1], ![-1, 1, 0, 1]),
  (![-1, 0, -1, -1], ![-1, 1, 0, 1]),
  (![-1, 0, -1, 0], ![-1, 1, 0, 1]),
  (![-1, 0, -1, 1], ![-1, 1, 0, 1]),
  (![-1, 0, 0, -1], ![-1, 1, 0, 1]),
  (![-1, 1, -1, -1], ![-1, 1, 0, 1]),
  (![-1, 1, -1, 0], ![-1, 1, 0, 1]),
  (![-1, 1, -1, 1], ![-1, 1, 0, 1]),
  (![-1, 1, 0, -1], ![-1, 1, 0, 1]),
  (![-1, 1, 0, 1], ![-1, 1, 0, 1])]

theorem part6b_length : part6b.length = 25 := rfl

theorem part6b_not_coord :
    ∀ p ∈ part6b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part6b, List.forall_mem_cons]
  exact ⟨notCoord_mm01_m100, notCoord_m0mm_m100, notCoord_m0m0_m100, notCoord_m0m1_m100, notCoord_m00m_m100, notCoord_m001_m100, notCoord_m1mm_m100, notCoord_m1m0_m100, notCoord_m10m_m100, notCoord_m100_m100, notCoord_mmmm_m101, notCoord_mmm0_m101, notCoord_mmm1_m101, notCoord_mm0m_m101, notCoord_mm00_m101, notCoord_mm01_m101, notCoord_m0mm_m101, notCoord_m0m0_m101, notCoord_m0m1_m101, notCoord_m00m_m101, notCoord_m1mm_m101, notCoord_m1m0_m101, notCoord_m1m1_m101, notCoord_m10m_m101, notCoord_m101_m101, fun _ h => nomatch h⟩

/-- Representatives part6c. -/
def part6c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, -1, 1], ![-1, 1, 0, 1]),
  (![0, -1, 0, 1], ![-1, 1, 0, 1]),
  (![-1, -1, -1, -1], ![0, -1, -1, -1]),
  (![-1, -1, -1, 0], ![0, -1, -1, -1]),
  (![-1, -1, -1, 1], ![0, -1, -1, -1]),
  (![-1, -1, 0, -1], ![0, -1, -1, -1]),
  (![-1, -1, 0, 0], ![0, -1, -1, -1]),
  (![-1, -1, 0, 1], ![0, -1, -1, -1]),
  (![-1, -1, 1, -1], ![0, -1, -1, -1]),
  (![-1, -1, 1, 0], ![0, -1, -1, -1]),
  (![-1, -1, 1, 1], ![0, -1, -1, -1]),
  (![-1, 0, -1, -1], ![0, -1, -1, -1]),
  (![-1, 0, -1, 0], ![0, -1, -1, -1]),
  (![-1, 0, -1, 1], ![0, -1, -1, -1]),
  (![-1, 0, 0, -1], ![0, -1, -1, -1]),
  (![-1, 0, 1, -1], ![0, -1, -1, -1]),
  (![-1, 1, -1, -1], ![0, -1, -1, -1]),
  (![-1, 1, -1, 0], ![0, -1, -1, -1]),
  (![-1, 1, -1, 1], ![0, -1, -1, -1]),
  (![-1, 1, 0, -1], ![0, -1, -1, -1])]

theorem part6c_length : part6c.length = 20 := rfl

theorem part6c_not_coord :
    ∀ p ∈ part6c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part6c, List.forall_mem_cons]
  exact ⟨notCoord_0mm1_m101, notCoord_0m01_m101, notCoord_mmmm_0mmm, notCoord_mmm0_0mmm, notCoord_mmm1_0mmm, notCoord_mm0m_0mmm, notCoord_mm00_0mmm, notCoord_mm01_0mmm, notCoord_mm1m_0mmm, notCoord_mm10_0mmm, notCoord_mm11_0mmm, notCoord_m0mm_0mmm, notCoord_m0m0_0mmm, notCoord_m0m1_0mmm, notCoord_m00m_0mmm, notCoord_m01m_0mmm, notCoord_m1mm_0mmm, notCoord_m1m0_0mmm, notCoord_m1m1_0mmm, notCoord_m10m_0mmm, fun _ h => nomatch h⟩

/-- The representatives of part 6. -/
def part6 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part6a ++ part6b ++ part6c

theorem part6_length : part6.length = 70 := rfl

theorem part6_not_coord :
    ∀ p ∈ part6, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part6, List.forall_mem_append, and_assoc]
  exact ⟨part6a_not_coord, part6b_not_coord, part6c_not_coord⟩

end KRAgg6
