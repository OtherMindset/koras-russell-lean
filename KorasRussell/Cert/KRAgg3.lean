-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB19
import KorasRussell.Cert.KRB20
import KorasRussell.Cert.KRB21
import KorasRussell.Cert.KRB22

/-!
# Koras–Russell LINW: critical representatives, part 3

For each of the 67 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part3` lists the representatives.
-/

noncomputable section

namespace KRAgg3

theorem notCoord_m001_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_m001_mm01

theorem notCoord_m1mm_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_m1mm_mm01

theorem notCoord_m1m0_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_m1m0_mm01

theorem notCoord_m1m1_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_m1m1_mm01

theorem notCoord_m100_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_m100_mm01

theorem notCoord_0mmm_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_0mmm_mm01

theorem notCoord_0m0m_mm01 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![-1, -1, 0, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_0m0m_mm01

theorem notCoord_mmmm_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mmmm_m0mm

theorem notCoord_mmm0_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mmm0_m0mm

theorem notCoord_mmm1_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mmm1_m0mm

theorem notCoord_mm0m_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mm0m_m0mm

theorem notCoord_mm00_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mm00_m0mm

theorem notCoord_mm01_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB19.crit_mm01_m0mm

theorem notCoord_mm1m_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_mm1m_m0mm

theorem notCoord_mm10_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_mm10_m0mm

theorem notCoord_mm11_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_mm11_m0mm

theorem notCoord_m0mm_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m0mm_m0mm

theorem notCoord_m000_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m000_m0mm

theorem notCoord_m001_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m001_m0mm

theorem notCoord_m1m0_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m1m0_m0mm

theorem notCoord_m1m1_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m1m1_m0mm

theorem notCoord_m10m_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m10m_m0mm

theorem notCoord_m100_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m100_m0mm

theorem notCoord_m101_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m101_m0mm

theorem notCoord_m11m_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m11m_m0mm

theorem notCoord_m110_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m110_m0mm

theorem notCoord_m111_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_m111_m0mm

theorem notCoord_0mm1_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_0mm1_m0mm

theorem notCoord_0m1m_m0mm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![-1, 0, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_0m1m_m0mm

theorem notCoord_mmmm_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB20.crit_mmmm_m0m0

theorem notCoord_mmm1_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mmm1_m0m0

theorem notCoord_mm0m_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm0m_m0m0

theorem notCoord_mm00_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm00_m0m0

theorem notCoord_mm01_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm01_m0m0

theorem notCoord_mm1m_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm1m_m0m0

theorem notCoord_mm10_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm10_m0m0

theorem notCoord_mm11_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm11_m0m0

theorem notCoord_m0m0_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m0m0_m0m0

theorem notCoord_m000_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m000_m0m0

theorem notCoord_m10m_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m10m_m0m0

theorem notCoord_m100_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m100_m0m0

theorem notCoord_m101_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m101_m0m0

theorem notCoord_m11m_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m11m_m0m0

theorem notCoord_m110_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m110_m0m0

theorem notCoord_m111_m0m0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![-1, 0, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_m111_m0m0

theorem notCoord_mmmm_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mmmm_m0m1

theorem notCoord_mmm0_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mmm0_m0m1

theorem notCoord_mmm1_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mmm1_m0m1

theorem notCoord_mm0m_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm0m_m0m1

theorem notCoord_mm00_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm00_m0m1

theorem notCoord_mm01_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB21.crit_mm01_m0m1

theorem notCoord_mm1m_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_mm1m_m0m1

theorem notCoord_mm10_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_mm10_m0m1

theorem notCoord_mm11_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_mm11_m0m1

theorem notCoord_m0m1_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m0m1_m0m1

theorem notCoord_m000_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m000_m0m1

theorem notCoord_m1mm_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m1mm_m0m1

theorem notCoord_m1m0_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m1m0_m0m1

theorem notCoord_m10m_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m10m_m0m1

theorem notCoord_m100_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m100_m0m1

theorem notCoord_m101_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m101_m0m1

theorem notCoord_m11m_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m11m_m0m1

theorem notCoord_m110_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m110_m0m1

theorem notCoord_m111_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_m111_m0m1

theorem notCoord_0mmm_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_0mmm_m0m1

theorem notCoord_0m11_m0m1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![-1, 0, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_0m11_m0m1

theorem notCoord_mmmm_m00m :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, 0, 0, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB22.crit_mmmm_m00m

/-- Representatives part3a. -/
def part3a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, 0, 0, 1], ![-1, -1, 0, 1]),
  (![-1, 1, -1, -1], ![-1, -1, 0, 1]),
  (![-1, 1, -1, 0], ![-1, -1, 0, 1]),
  (![-1, 1, -1, 1], ![-1, -1, 0, 1]),
  (![-1, 1, 0, 0], ![-1, -1, 0, 1]),
  (![0, -1, -1, -1], ![-1, -1, 0, 1]),
  (![0, -1, 0, -1], ![-1, -1, 0, 1]),
  (![-1, -1, -1, -1], ![-1, 0, -1, -1]),
  (![-1, -1, -1, 0], ![-1, 0, -1, -1]),
  (![-1, -1, -1, 1], ![-1, 0, -1, -1]),
  (![-1, -1, 0, -1], ![-1, 0, -1, -1]),
  (![-1, -1, 0, 0], ![-1, 0, -1, -1]),
  (![-1, -1, 0, 1], ![-1, 0, -1, -1]),
  (![-1, -1, 1, -1], ![-1, 0, -1, -1]),
  (![-1, -1, 1, 0], ![-1, 0, -1, -1]),
  (![-1, -1, 1, 1], ![-1, 0, -1, -1]),
  (![-1, 0, -1, -1], ![-1, 0, -1, -1]),
  (![-1, 0, 0, 0], ![-1, 0, -1, -1]),
  (![-1, 0, 0, 1], ![-1, 0, -1, -1]),
  (![-1, 1, -1, 0], ![-1, 0, -1, -1]),
  (![-1, 1, -1, 1], ![-1, 0, -1, -1]),
  (![-1, 1, 0, -1], ![-1, 0, -1, -1]),
  (![-1, 1, 0, 0], ![-1, 0, -1, -1]),
  (![-1, 1, 0, 1], ![-1, 0, -1, -1]),
  (![-1, 1, 1, -1], ![-1, 0, -1, -1])]

theorem part3a_length : part3a.length = 25 := rfl

theorem part3a_not_coord :
    ∀ p ∈ part3a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part3a, List.forall_mem_cons]
  exact ⟨notCoord_m001_mm01, notCoord_m1mm_mm01, notCoord_m1m0_mm01, notCoord_m1m1_mm01, notCoord_m100_mm01, notCoord_0mmm_mm01, notCoord_0m0m_mm01, notCoord_mmmm_m0mm, notCoord_mmm0_m0mm, notCoord_mmm1_m0mm, notCoord_mm0m_m0mm, notCoord_mm00_m0mm, notCoord_mm01_m0mm, notCoord_mm1m_m0mm, notCoord_mm10_m0mm, notCoord_mm11_m0mm, notCoord_m0mm_m0mm, notCoord_m000_m0mm, notCoord_m001_m0mm, notCoord_m1m0_m0mm, notCoord_m1m1_m0mm, notCoord_m10m_m0mm, notCoord_m100_m0mm, notCoord_m101_m0mm, notCoord_m11m_m0mm, fun _ h => nomatch h⟩

/-- Representatives part3b. -/
def part3b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, 1, 1, 0], ![-1, 0, -1, -1]),
  (![-1, 1, 1, 1], ![-1, 0, -1, -1]),
  (![0, -1, -1, 1], ![-1, 0, -1, -1]),
  (![0, -1, 1, -1], ![-1, 0, -1, -1]),
  (![-1, -1, -1, -1], ![-1, 0, -1, 0]),
  (![-1, -1, -1, 1], ![-1, 0, -1, 0]),
  (![-1, -1, 0, -1], ![-1, 0, -1, 0]),
  (![-1, -1, 0, 0], ![-1, 0, -1, 0]),
  (![-1, -1, 0, 1], ![-1, 0, -1, 0]),
  (![-1, -1, 1, -1], ![-1, 0, -1, 0]),
  (![-1, -1, 1, 0], ![-1, 0, -1, 0]),
  (![-1, -1, 1, 1], ![-1, 0, -1, 0]),
  (![-1, 0, -1, 0], ![-1, 0, -1, 0]),
  (![-1, 0, 0, 0], ![-1, 0, -1, 0]),
  (![-1, 1, 0, -1], ![-1, 0, -1, 0]),
  (![-1, 1, 0, 0], ![-1, 0, -1, 0]),
  (![-1, 1, 0, 1], ![-1, 0, -1, 0]),
  (![-1, 1, 1, -1], ![-1, 0, -1, 0]),
  (![-1, 1, 1, 0], ![-1, 0, -1, 0]),
  (![-1, 1, 1, 1], ![-1, 0, -1, 0]),
  (![-1, -1, -1, -1], ![-1, 0, -1, 1]),
  (![-1, -1, -1, 0], ![-1, 0, -1, 1]),
  (![-1, -1, -1, 1], ![-1, 0, -1, 1]),
  (![-1, -1, 0, -1], ![-1, 0, -1, 1]),
  (![-1, -1, 0, 0], ![-1, 0, -1, 1])]

theorem part3b_length : part3b.length = 25 := rfl

theorem part3b_not_coord :
    ∀ p ∈ part3b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part3b, List.forall_mem_cons]
  exact ⟨notCoord_m110_m0mm, notCoord_m111_m0mm, notCoord_0mm1_m0mm, notCoord_0m1m_m0mm, notCoord_mmmm_m0m0, notCoord_mmm1_m0m0, notCoord_mm0m_m0m0, notCoord_mm00_m0m0, notCoord_mm01_m0m0, notCoord_mm1m_m0m0, notCoord_mm10_m0m0, notCoord_mm11_m0m0, notCoord_m0m0_m0m0, notCoord_m000_m0m0, notCoord_m10m_m0m0, notCoord_m100_m0m0, notCoord_m101_m0m0, notCoord_m11m_m0m0, notCoord_m110_m0m0, notCoord_m111_m0m0, notCoord_mmmm_m0m1, notCoord_mmm0_m0m1, notCoord_mmm1_m0m1, notCoord_mm0m_m0m1, notCoord_mm00_m0m1, fun _ h => nomatch h⟩

/-- Representatives part3c. -/
def part3c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, 0, 1], ![-1, 0, -1, 1]),
  (![-1, -1, 1, -1], ![-1, 0, -1, 1]),
  (![-1, -1, 1, 0], ![-1, 0, -1, 1]),
  (![-1, -1, 1, 1], ![-1, 0, -1, 1]),
  (![-1, 0, -1, 1], ![-1, 0, -1, 1]),
  (![-1, 0, 0, 0], ![-1, 0, -1, 1]),
  (![-1, 1, -1, -1], ![-1, 0, -1, 1]),
  (![-1, 1, -1, 0], ![-1, 0, -1, 1]),
  (![-1, 1, 0, -1], ![-1, 0, -1, 1]),
  (![-1, 1, 0, 0], ![-1, 0, -1, 1]),
  (![-1, 1, 0, 1], ![-1, 0, -1, 1]),
  (![-1, 1, 1, -1], ![-1, 0, -1, 1]),
  (![-1, 1, 1, 0], ![-1, 0, -1, 1]),
  (![-1, 1, 1, 1], ![-1, 0, -1, 1]),
  (![0, -1, -1, -1], ![-1, 0, -1, 1]),
  (![0, -1, 1, 1], ![-1, 0, -1, 1]),
  (![-1, -1, -1, -1], ![-1, 0, 0, -1])]

theorem part3c_length : part3c.length = 17 := rfl

theorem part3c_not_coord :
    ∀ p ∈ part3c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part3c, List.forall_mem_cons]
  exact ⟨notCoord_mm01_m0m1, notCoord_mm1m_m0m1, notCoord_mm10_m0m1, notCoord_mm11_m0m1, notCoord_m0m1_m0m1, notCoord_m000_m0m1, notCoord_m1mm_m0m1, notCoord_m1m0_m0m1, notCoord_m10m_m0m1, notCoord_m100_m0m1, notCoord_m101_m0m1, notCoord_m11m_m0m1, notCoord_m110_m0m1, notCoord_m111_m0m1, notCoord_0mmm_m0m1, notCoord_0m11_m0m1, notCoord_mmmm_m00m, fun _ h => nomatch h⟩

/-- The representatives of part 3. -/
def part3 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part3a ++ part3b ++ part3c

theorem part3_length : part3.length = 67 := rfl

theorem part3_not_coord :
    ∀ p ∈ part3, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part3, List.forall_mem_append, and_assoc]
  exact ⟨part3a_not_coord, part3b_not_coord, part3c_not_coord⟩

end KRAgg3
