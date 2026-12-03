-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB59
import KorasRussell.Cert.KRB60
import KorasRussell.Cert.KRB61
import KorasRussell.Cert.KRB62
import KorasRussell.Cert.KRB63

/-!
# Koras–Russell LINW: critical representatives, part 8

For each of the 75 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part8` lists the representatives.
-/

noncomputable section

namespace KRAgg8

theorem notCoord_0m01_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_0m01_0mm1

theorem notCoord_0m10_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_0m10_0mm1

theorem notCoord_00mm_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_00mm_0mm1

theorem notCoord_mmmm_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mmmm_0m0m

theorem notCoord_mmm0_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mmm0_0m0m

theorem notCoord_mmm1_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mmm1_0m0m

theorem notCoord_mm0m_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mm0m_0m0m

theorem notCoord_mm00_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mm00_0m0m

theorem notCoord_mm01_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB59.crit_mm01_0m0m

theorem notCoord_m0mm_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_m0mm_0m0m

theorem notCoord_m00m_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_m00m_0m0m

theorem notCoord_m1mm_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_m1mm_0m0m

theorem notCoord_m10m_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_m10m_0m0m

theorem notCoord_0mmm_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0mmm_0m0m

theorem notCoord_0mm0_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0mm0_0m0m

theorem notCoord_0mm1_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0mm1_0m0m

theorem notCoord_0m0m_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0m0m_0m0m

theorem notCoord_0m00_0m0m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 0] ![0, -1, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0m00_0m0m

theorem notCoord_mmmm_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmmm_0m00

theorem notCoord_mmm0_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmm0_0m00

theorem notCoord_mmm1_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmm1_0m00

theorem notCoord_mm0m_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mm0m_0m00

theorem notCoord_mm00_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mm00_0m00

theorem notCoord_mm01_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mm01_0m00

theorem notCoord_0m00_0m00 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 0] ![0, -1, 0, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_0m00_0m00

theorem notCoord_mmmm_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmmm_0m01

theorem notCoord_mmm0_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmm0_0m01

theorem notCoord_mmm1_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB60.crit_mmm1_0m01

theorem notCoord_mm0m_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mm0m_0m01

theorem notCoord_mm00_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mm00_0m01

theorem notCoord_mm01_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mm01_0m01

theorem notCoord_m0m1_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m0m1_0m01

theorem notCoord_m001_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m001_0m01

theorem notCoord_m1m1_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m1m1_0m01

theorem notCoord_m101_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m101_0m01

theorem notCoord_0mmm_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_0mmm_0m01

theorem notCoord_0mm0_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_0mm0_0m01

theorem notCoord_0mm1_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_0mm1_0m01

theorem notCoord_0m0m_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_0m0m_0m01

theorem notCoord_0m01_0m01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![0, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_0m01_0m01

theorem notCoord_mmmm_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mmmm_00mm

theorem notCoord_mmm0_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mmm0_00mm

theorem notCoord_mmm1_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mmm1_00mm

theorem notCoord_mm0m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mm0m_00mm

theorem notCoord_mm1m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_mm1m_00mm

theorem notCoord_m0mm_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m0mm_00mm

theorem notCoord_m00m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m00m_00mm

theorem notCoord_m1mm_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m1mm_00mm

theorem notCoord_m1m0_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB61.crit_m1m0_00mm

theorem notCoord_m1m1_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m1m1_00mm

theorem notCoord_m10m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m10m_00mm

theorem notCoord_m11m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m11m_00mm

theorem notCoord_0mmm_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0mmm_00mm

theorem notCoord_0mm0_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0mm0_00mm

theorem notCoord_0mm1_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0mm1_00mm

theorem notCoord_0m0m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0m0m_00mm

theorem notCoord_0m1m_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0m1m_00mm

theorem notCoord_00mm_00mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, -1] ![0, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_00mm_00mm

theorem notCoord_mmmm_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_mmmm_00m0

theorem notCoord_mmm0_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_mmm0_00m0

theorem notCoord_mmm1_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_mmm1_00m0

theorem notCoord_m0m0_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m0m0_00m0

theorem notCoord_m1mm_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m1mm_00m0

theorem notCoord_m1m0_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m1m0_00m0

theorem notCoord_m1m1_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m1m1_00m0

theorem notCoord_0mmm_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0mmm_00m0

theorem notCoord_0mm1_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_0mm1_00m0

theorem notCoord_00m0_00m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, 0] ![0, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_00m0_00m0

theorem notCoord_mmmm_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_mmmm_000m

theorem notCoord_mm0m_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_mm0m_000m

theorem notCoord_m00m_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m00m_000m

theorem notCoord_m1mm_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m1mm_000m

theorem notCoord_m10m_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB62.crit_m10m_000m

theorem notCoord_0mmm_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB63.crit_0mmm_000m

theorem notCoord_000m_000m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, 0, -1] ![0, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB63.crit_000m_000m

/-- Representatives part8a. -/
def part8a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, 0, 1], ![0, -1, -1, 1]),
  (![0, -1, 1, 0], ![0, -1, -1, 1]),
  (![0, 0, -1, -1], ![0, -1, -1, 1]),
  (![-1, -1, -1, -1], ![0, -1, 0, -1]),
  (![-1, -1, -1, 0], ![0, -1, 0, -1]),
  (![-1, -1, -1, 1], ![0, -1, 0, -1]),
  (![-1, -1, 0, -1], ![0, -1, 0, -1]),
  (![-1, -1, 0, 0], ![0, -1, 0, -1]),
  (![-1, -1, 0, 1], ![0, -1, 0, -1]),
  (![-1, 0, -1, -1], ![0, -1, 0, -1]),
  (![-1, 0, 0, -1], ![0, -1, 0, -1]),
  (![-1, 1, -1, -1], ![0, -1, 0, -1]),
  (![-1, 1, 0, -1], ![0, -1, 0, -1]),
  (![0, -1, -1, -1], ![0, -1, 0, -1]),
  (![0, -1, -1, 0], ![0, -1, 0, -1]),
  (![0, -1, -1, 1], ![0, -1, 0, -1]),
  (![0, -1, 0, -1], ![0, -1, 0, -1]),
  (![0, -1, 0, 0], ![0, -1, 0, -1]),
  (![-1, -1, -1, -1], ![0, -1, 0, 0]),
  (![-1, -1, -1, 0], ![0, -1, 0, 0]),
  (![-1, -1, -1, 1], ![0, -1, 0, 0]),
  (![-1, -1, 0, -1], ![0, -1, 0, 0]),
  (![-1, -1, 0, 0], ![0, -1, 0, 0]),
  (![-1, -1, 0, 1], ![0, -1, 0, 0]),
  (![0, -1, 0, 0], ![0, -1, 0, 0])]

theorem part8a_length : part8a.length = 25 := rfl

theorem part8a_not_coord :
    ∀ p ∈ part8a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part8a, List.forall_mem_cons]
  exact ⟨notCoord_0m01_0mm1, notCoord_0m10_0mm1, notCoord_00mm_0mm1, notCoord_mmmm_0m0m, notCoord_mmm0_0m0m, notCoord_mmm1_0m0m, notCoord_mm0m_0m0m, notCoord_mm00_0m0m, notCoord_mm01_0m0m, notCoord_m0mm_0m0m, notCoord_m00m_0m0m, notCoord_m1mm_0m0m, notCoord_m10m_0m0m, notCoord_0mmm_0m0m, notCoord_0mm0_0m0m, notCoord_0mm1_0m0m, notCoord_0m0m_0m0m, notCoord_0m00_0m0m, notCoord_mmmm_0m00, notCoord_mmm0_0m00, notCoord_mmm1_0m00, notCoord_mm0m_0m00, notCoord_mm00_0m00, notCoord_mm01_0m00, notCoord_0m00_0m00, fun _ h => nomatch h⟩

/-- Representatives part8b. -/
def part8b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, -1], ![0, -1, 0, 1]),
  (![-1, -1, -1, 0], ![0, -1, 0, 1]),
  (![-1, -1, -1, 1], ![0, -1, 0, 1]),
  (![-1, -1, 0, -1], ![0, -1, 0, 1]),
  (![-1, -1, 0, 0], ![0, -1, 0, 1]),
  (![-1, -1, 0, 1], ![0, -1, 0, 1]),
  (![-1, 0, -1, 1], ![0, -1, 0, 1]),
  (![-1, 0, 0, 1], ![0, -1, 0, 1]),
  (![-1, 1, -1, 1], ![0, -1, 0, 1]),
  (![-1, 1, 0, 1], ![0, -1, 0, 1]),
  (![0, -1, -1, -1], ![0, -1, 0, 1]),
  (![0, -1, -1, 0], ![0, -1, 0, 1]),
  (![0, -1, -1, 1], ![0, -1, 0, 1]),
  (![0, -1, 0, -1], ![0, -1, 0, 1]),
  (![0, -1, 0, 1], ![0, -1, 0, 1]),
  (![-1, -1, -1, -1], ![0, 0, -1, -1]),
  (![-1, -1, -1, 0], ![0, 0, -1, -1]),
  (![-1, -1, -1, 1], ![0, 0, -1, -1]),
  (![-1, -1, 0, -1], ![0, 0, -1, -1]),
  (![-1, -1, 1, -1], ![0, 0, -1, -1]),
  (![-1, 0, -1, -1], ![0, 0, -1, -1]),
  (![-1, 0, 0, -1], ![0, 0, -1, -1]),
  (![-1, 1, -1, -1], ![0, 0, -1, -1]),
  (![-1, 1, -1, 0], ![0, 0, -1, -1]),
  (![-1, 1, -1, 1], ![0, 0, -1, -1])]

theorem part8b_length : part8b.length = 25 := rfl

theorem part8b_not_coord :
    ∀ p ∈ part8b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part8b, List.forall_mem_cons]
  exact ⟨notCoord_mmmm_0m01, notCoord_mmm0_0m01, notCoord_mmm1_0m01, notCoord_mm0m_0m01, notCoord_mm00_0m01, notCoord_mm01_0m01, notCoord_m0m1_0m01, notCoord_m001_0m01, notCoord_m1m1_0m01, notCoord_m101_0m01, notCoord_0mmm_0m01, notCoord_0mm0_0m01, notCoord_0mm1_0m01, notCoord_0m0m_0m01, notCoord_0m01_0m01, notCoord_mmmm_00mm, notCoord_mmm0_00mm, notCoord_mmm1_00mm, notCoord_mm0m_00mm, notCoord_mm1m_00mm, notCoord_m0mm_00mm, notCoord_m00m_00mm, notCoord_m1mm_00mm, notCoord_m1m0_00mm, notCoord_m1m1_00mm, fun _ h => nomatch h⟩

/-- Representatives part8c. -/
def part8c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, 1, 0, -1], ![0, 0, -1, -1]),
  (![-1, 1, 1, -1], ![0, 0, -1, -1]),
  (![0, -1, -1, -1], ![0, 0, -1, -1]),
  (![0, -1, -1, 0], ![0, 0, -1, -1]),
  (![0, -1, -1, 1], ![0, 0, -1, -1]),
  (![0, -1, 0, -1], ![0, 0, -1, -1]),
  (![0, -1, 1, -1], ![0, 0, -1, -1]),
  (![0, 0, -1, -1], ![0, 0, -1, -1]),
  (![-1, -1, -1, -1], ![0, 0, -1, 0]),
  (![-1, -1, -1, 0], ![0, 0, -1, 0]),
  (![-1, -1, -1, 1], ![0, 0, -1, 0]),
  (![-1, 0, -1, 0], ![0, 0, -1, 0]),
  (![-1, 1, -1, -1], ![0, 0, -1, 0]),
  (![-1, 1, -1, 0], ![0, 0, -1, 0]),
  (![-1, 1, -1, 1], ![0, 0, -1, 0]),
  (![0, -1, -1, -1], ![0, 0, -1, 0]),
  (![0, -1, -1, 1], ![0, 0, -1, 0]),
  (![0, 0, -1, 0], ![0, 0, -1, 0]),
  (![-1, -1, -1, -1], ![0, 0, 0, -1]),
  (![-1, -1, 0, -1], ![0, 0, 0, -1]),
  (![-1, 0, 0, -1], ![0, 0, 0, -1]),
  (![-1, 1, -1, -1], ![0, 0, 0, -1]),
  (![-1, 1, 0, -1], ![0, 0, 0, -1]),
  (![0, -1, -1, -1], ![0, 0, 0, -1]),
  (![0, 0, 0, -1], ![0, 0, 0, -1])]

theorem part8c_length : part8c.length = 25 := rfl

theorem part8c_not_coord :
    ∀ p ∈ part8c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part8c, List.forall_mem_cons]
  exact ⟨notCoord_m10m_00mm, notCoord_m11m_00mm, notCoord_0mmm_00mm, notCoord_0mm0_00mm, notCoord_0mm1_00mm, notCoord_0m0m_00mm, notCoord_0m1m_00mm, notCoord_00mm_00mm, notCoord_mmmm_00m0, notCoord_mmm0_00m0, notCoord_mmm1_00m0, notCoord_m0m0_00m0, notCoord_m1mm_00m0, notCoord_m1m0_00m0, notCoord_m1m1_00m0, notCoord_0mmm_00m0, notCoord_0mm1_00m0, notCoord_00m0_00m0, notCoord_mmmm_000m, notCoord_mm0m_000m, notCoord_m00m_000m, notCoord_m1mm_000m, notCoord_m10m_000m, notCoord_0mmm_000m, notCoord_000m_000m, fun _ h => nomatch h⟩

/-- The representatives of part 8. -/
def part8 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part8a ++ part8b ++ part8c

theorem part8_length : part8.length = 75 := rfl

theorem part8_not_coord :
    ∀ p ∈ part8, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part8, List.forall_mem_append, and_assoc]
  exact ⟨part8a_not_coord, part8b_not_coord, part8c_not_coord⟩

end KRAgg8
