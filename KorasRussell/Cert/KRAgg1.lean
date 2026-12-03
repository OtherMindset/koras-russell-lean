-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB01
import KorasRussell.Cert.KRB02
import KorasRussell.Cert.KRB03
import KorasRussell.Cert.KRB04
import KorasRussell.Cert.KRB05
import KorasRussell.Cert.KRB06
import KorasRussell.Cert.KRB07
import KorasRussell.Cert.KRB08
import KorasRussell.Cert.KRB09

/-!
# Koras–Russell LINW: critical representatives, part 1

For each of the 54 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part1` lists the representatives.
-/

noncomputable section

namespace KRAgg1

theorem notCoord_mmmm_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mmmm_mmmm

theorem notCoord_mmm0_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mmm0_mmmm

theorem notCoord_mm0m_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mm0m_mmmm

theorem notCoord_mm00_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mm00_mmmm

theorem notCoord_mm01_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mm01_mmmm

theorem notCoord_mm10_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB01.crit_mm10_mmmm

theorem notCoord_m0mm_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m0mm_mmmm

theorem notCoord_m0m0_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m0m0_mmmm

theorem notCoord_m0m1_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m0m1_mmmm

theorem notCoord_m00m_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m00m_mmmm

theorem notCoord_m000_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m000_mmmm

theorem notCoord_m001_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB02.crit_m001_mmmm

theorem notCoord_m01m_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB03.crit_m01m_mmmm

theorem notCoord_m010_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB03.crit_m010_mmmm

theorem notCoord_m011_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB03.crit_m011_mmmm

theorem notCoord_m1m0_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB04.crit_m1m0_mmmm

theorem notCoord_m10m_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB04.crit_m10m_mmmm

theorem notCoord_m100_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB04.crit_m100_mmmm

theorem notCoord_m101_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB04.crit_m101_mmmm

theorem notCoord_m110_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB04.crit_m110_mmmm

theorem notCoord_0mm1_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB05.crit_0mm1_mmmm

theorem notCoord_0m01_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB05.crit_0m01_mmmm

theorem notCoord_0m1m_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB05.crit_0m1m_mmmm

theorem notCoord_0m10_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 0] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB06.crit_0m10_mmmm

theorem notCoord_0m11_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB06.crit_0m11_mmmm

theorem notCoord_00m1_mmmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, 1] ![-1, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB06.crit_00m1_mmmm

theorem notCoord_mmmm_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB06.crit_mmmm_mmm0

theorem notCoord_mmm0_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB06.crit_mmm0_mmm0

theorem notCoord_mm0m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_mm0m_mmm0

theorem notCoord_mm00_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_mm00_mmm0

theorem notCoord_mm01_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_mm01_mmm0

theorem notCoord_mm1m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_mm1m_mmm0

theorem notCoord_mm11_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_mm11_mmm0

theorem notCoord_m0mm_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_m0mm_mmm0

theorem notCoord_m0m0_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_m0m0_mmm0

theorem notCoord_m0m1_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_m0m1_mmm0

theorem notCoord_m00m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_m00m_mmm0

theorem notCoord_m000_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB07.crit_m000_mmm0

theorem notCoord_m001_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m001_mmm0

theorem notCoord_m01m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m01m_mmm0

theorem notCoord_m010_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m010_mmm0

theorem notCoord_m011_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m011_mmm0

theorem notCoord_m1mm_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m1mm_mmm0

theorem notCoord_m1m1_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m1m1_mmm0

theorem notCoord_m10m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m10m_mmm0

theorem notCoord_m100_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB08.crit_m100_mmm0

theorem notCoord_m101_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_m101_mmm0

theorem notCoord_m11m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_m11m_mmm0

theorem notCoord_m111_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_m111_mmm0

theorem notCoord_0m1m_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_0m1m_mmm0

theorem notCoord_0m10_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 0] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_0m10_mmm0

theorem notCoord_0m11_mmm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![-1, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_0m11_mmm0

theorem notCoord_mmmm_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_mmmm_mmm1

theorem notCoord_mmm1_mmm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![-1, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB09.crit_mmm1_mmm1

/-- Representatives part1a. -/
def part1a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, -1, -1, -1], ![-1, -1, -1, -1]),
  (![-1, -1, -1, 0], ![-1, -1, -1, -1]),
  (![-1, -1, 0, -1], ![-1, -1, -1, -1]),
  (![-1, -1, 0, 0], ![-1, -1, -1, -1]),
  (![-1, -1, 0, 1], ![-1, -1, -1, -1]),
  (![-1, -1, 1, 0], ![-1, -1, -1, -1]),
  (![-1, 0, -1, -1], ![-1, -1, -1, -1]),
  (![-1, 0, -1, 0], ![-1, -1, -1, -1]),
  (![-1, 0, -1, 1], ![-1, -1, -1, -1]),
  (![-1, 0, 0, -1], ![-1, -1, -1, -1]),
  (![-1, 0, 0, 0], ![-1, -1, -1, -1]),
  (![-1, 0, 0, 1], ![-1, -1, -1, -1]),
  (![-1, 0, 1, -1], ![-1, -1, -1, -1]),
  (![-1, 0, 1, 0], ![-1, -1, -1, -1]),
  (![-1, 0, 1, 1], ![-1, -1, -1, -1]),
  (![-1, 1, -1, 0], ![-1, -1, -1, -1]),
  (![-1, 1, 0, -1], ![-1, -1, -1, -1]),
  (![-1, 1, 0, 0], ![-1, -1, -1, -1]),
  (![-1, 1, 0, 1], ![-1, -1, -1, -1]),
  (![-1, 1, 1, 0], ![-1, -1, -1, -1]),
  (![0, -1, -1, 1], ![-1, -1, -1, -1]),
  (![0, -1, 0, 1], ![-1, -1, -1, -1]),
  (![0, -1, 1, -1], ![-1, -1, -1, -1]),
  (![0, -1, 1, 0], ![-1, -1, -1, -1]),
  (![0, -1, 1, 1], ![-1, -1, -1, -1])]

theorem part1a_length : part1a.length = 25 := rfl

theorem part1a_not_coord :
    ∀ p ∈ part1a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part1a, List.forall_mem_cons]
  exact ⟨notCoord_mmmm_mmmm, notCoord_mmm0_mmmm, notCoord_mm0m_mmmm, notCoord_mm00_mmmm, notCoord_mm01_mmmm, notCoord_mm10_mmmm, notCoord_m0mm_mmmm, notCoord_m0m0_mmmm, notCoord_m0m1_mmmm, notCoord_m00m_mmmm, notCoord_m000_mmmm, notCoord_m001_mmmm, notCoord_m01m_mmmm, notCoord_m010_mmmm, notCoord_m011_mmmm, notCoord_m1m0_mmmm, notCoord_m10m_mmmm, notCoord_m100_mmmm, notCoord_m101_mmmm, notCoord_m110_mmmm, notCoord_0mm1_mmmm, notCoord_0m01_mmmm, notCoord_0m1m_mmmm, notCoord_0m10_mmmm, notCoord_0m11_mmmm, fun _ h => nomatch h⟩

/-- Representatives part1b. -/
def part1b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, 0, -1, 1], ![-1, -1, -1, -1]),
  (![-1, -1, -1, -1], ![-1, -1, -1, 0]),
  (![-1, -1, -1, 0], ![-1, -1, -1, 0]),
  (![-1, -1, 0, -1], ![-1, -1, -1, 0]),
  (![-1, -1, 0, 0], ![-1, -1, -1, 0]),
  (![-1, -1, 0, 1], ![-1, -1, -1, 0]),
  (![-1, -1, 1, -1], ![-1, -1, -1, 0]),
  (![-1, -1, 1, 1], ![-1, -1, -1, 0]),
  (![-1, 0, -1, -1], ![-1, -1, -1, 0]),
  (![-1, 0, -1, 0], ![-1, -1, -1, 0]),
  (![-1, 0, -1, 1], ![-1, -1, -1, 0]),
  (![-1, 0, 0, -1], ![-1, -1, -1, 0]),
  (![-1, 0, 0, 0], ![-1, -1, -1, 0]),
  (![-1, 0, 0, 1], ![-1, -1, -1, 0]),
  (![-1, 0, 1, -1], ![-1, -1, -1, 0]),
  (![-1, 0, 1, 0], ![-1, -1, -1, 0]),
  (![-1, 0, 1, 1], ![-1, -1, -1, 0]),
  (![-1, 1, -1, -1], ![-1, -1, -1, 0]),
  (![-1, 1, -1, 1], ![-1, -1, -1, 0]),
  (![-1, 1, 0, -1], ![-1, -1, -1, 0]),
  (![-1, 1, 0, 0], ![-1, -1, -1, 0]),
  (![-1, 1, 0, 1], ![-1, -1, -1, 0]),
  (![-1, 1, 1, -1], ![-1, -1, -1, 0]),
  (![-1, 1, 1, 1], ![-1, -1, -1, 0]),
  (![0, -1, 1, -1], ![-1, -1, -1, 0])]

theorem part1b_length : part1b.length = 25 := rfl

theorem part1b_not_coord :
    ∀ p ∈ part1b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part1b, List.forall_mem_cons]
  exact ⟨notCoord_00m1_mmmm, notCoord_mmmm_mmm0, notCoord_mmm0_mmm0, notCoord_mm0m_mmm0, notCoord_mm00_mmm0, notCoord_mm01_mmm0, notCoord_mm1m_mmm0, notCoord_mm11_mmm0, notCoord_m0mm_mmm0, notCoord_m0m0_mmm0, notCoord_m0m1_mmm0, notCoord_m00m_mmm0, notCoord_m000_mmm0, notCoord_m001_mmm0, notCoord_m01m_mmm0, notCoord_m010_mmm0, notCoord_m011_mmm0, notCoord_m1mm_mmm0, notCoord_m1m1_mmm0, notCoord_m10m_mmm0, notCoord_m100_mmm0, notCoord_m101_mmm0, notCoord_m11m_mmm0, notCoord_m111_mmm0, notCoord_0m1m_mmm0, fun _ h => nomatch h⟩

/-- Representatives part1c. -/
def part1c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, 1, 0], ![-1, -1, -1, 0]),
  (![0, -1, 1, 1], ![-1, -1, -1, 0]),
  (![-1, -1, -1, -1], ![-1, -1, -1, 1]),
  (![-1, -1, -1, 1], ![-1, -1, -1, 1])]

theorem part1c_length : part1c.length = 4 := rfl

theorem part1c_not_coord :
    ∀ p ∈ part1c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part1c, List.forall_mem_cons]
  exact ⟨notCoord_0m10_mmm0, notCoord_0m11_mmm0, notCoord_mmmm_mmm1, notCoord_mmm1_mmm1, fun _ h => nomatch h⟩

/-- The representatives of part 1. -/
def part1 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part1a ++ part1b ++ part1c

theorem part1_length : part1.length = 54 := rfl

theorem part1_not_coord :
    ∀ p ∈ part1, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part1, List.forall_mem_append, and_assoc]
  exact ⟨part1a_not_coord, part1b_not_coord, part1c_not_coord⟩

end KRAgg1
