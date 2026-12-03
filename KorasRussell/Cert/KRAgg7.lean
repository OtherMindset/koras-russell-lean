-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Coord.CoordLemma
import KorasRussell.Cert.KRB50
import KorasRussell.Cert.KRB51
import KorasRussell.Cert.KRB52
import KorasRussell.Cert.KRB53
import KorasRussell.Cert.KRB54
import KorasRussell.Cert.KRB55
import KorasRussell.Cert.KRB56
import KorasRussell.Cert.KRB57
import KorasRussell.Cert.KRB58

/-!
# Koras–Russell LINW: critical representatives, part 7

For each of the 53 representatives `(l0, l1)` below (census classes of LINW with a critical
point), `l0 + w·l1` is not a coordinate of `X × A¹` over `ℂ`, by `KorasRussell.LinwCrit.not_isCoord`
applied to the certificate `KRBnn.crit_…`. `part7` lists the representatives.
-/

noncomputable section

namespace KRAgg7

theorem notCoord_m11m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_m11m_0mmm

theorem notCoord_0mmm_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_0mmm_0mmm

theorem notCoord_0mm0_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_0mm0_0mmm

theorem notCoord_0m0m_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_0m0m_0mmm

theorem notCoord_0m00_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_0m00_0mmm

theorem notCoord_0m01_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB50.crit_0m01_0mmm

theorem notCoord_0m10_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 0] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_0m10_0mmm

theorem notCoord_00m1_0mmm :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, 0, -1, 1] ![0, -1, -1, -1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_00m1_0mmm

theorem notCoord_mmmm_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mmmm_0mm0

theorem notCoord_mmm0_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mmm0_0mm0

theorem notCoord_mmm1_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mmm1_0mm0

theorem notCoord_mm0m_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mm0m_0mm0

theorem notCoord_mm00_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mm00_0mm0

theorem notCoord_mm01_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mm01_0mm0

theorem notCoord_mm1m_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mm1m_0mm0

theorem notCoord_mm10_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB51.crit_mm10_0mm0

theorem notCoord_mm11_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_mm11_0mm0

theorem notCoord_m0mm_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m0mm_0mm0

theorem notCoord_m0m0_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m0m0_0mm0

theorem notCoord_m0m1_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m0m1_0mm0

theorem notCoord_m1mm_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m1mm_0mm0

theorem notCoord_m1m0_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m1m0_0mm0

theorem notCoord_m1m1_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_m1m1_0mm0

theorem notCoord_0mmm_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_0mmm_0mm0

theorem notCoord_0mm0_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_0mm0_0mm0

theorem notCoord_0m0m_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB52.crit_0m0m_0mm0

theorem notCoord_0m00_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 0] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_0m00_0mm0

theorem notCoord_0m01_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_0m01_0mm0

theorem notCoord_0m1m_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, -1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_0m1m_0mm0

theorem notCoord_0m11_0mm0 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 1, 1] ![0, -1, -1, 0]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_0m11_0mm0

theorem notCoord_mmmm_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_mmmm_0mm1

theorem notCoord_mmm0_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_mmm0_0mm1

theorem notCoord_mmm1_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, -1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB53.crit_mmm1_0mm1

theorem notCoord_mm0m_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB54.crit_mm0m_0mm1

theorem notCoord_mm00_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB54.crit_mm00_0mm1

theorem notCoord_mm01_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 0, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB54.crit_mm01_0mm1

theorem notCoord_mm1m_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB54.crit_mm1m_0mm1

theorem notCoord_mm10_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB55.crit_mm10_0mm1

theorem notCoord_mm11_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, -1, 1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB55.crit_mm11_0mm1

theorem notCoord_m0mm_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB55.crit_m0mm_0mm1

theorem notCoord_m0m0_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB56.crit_m0m0_0mm1

theorem notCoord_m0m1_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, -1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB56.crit_m0m1_0mm1

theorem notCoord_m001_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 0, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB56.crit_m001_0mm1

theorem notCoord_m011_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 0, 1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB56.crit_m011_0mm1

theorem notCoord_m1mm_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB57.crit_m1mm_0mm1

theorem notCoord_m1m0_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB57.crit_m1m0_0mm1

theorem notCoord_m1m1_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, -1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB57.crit_m1m1_0mm1

theorem notCoord_m101_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 0, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_m101_0mm1

theorem notCoord_m111_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![-1, 1, 1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_m111_0mm1

theorem notCoord_0mmm_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_0mmm_0mm1

theorem notCoord_0mm1_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, -1, 1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_0mm1_0mm1

theorem notCoord_0m0m_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, -1] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_0m0m_0mm1

theorem notCoord_0m00_0mm1 :
    ¬ KorasRussell.IsCoord (KorasRussell.linw (K := ℂ) ![0, -1, 0, 0] ![0, -1, -1, 1]) :=
  KorasRussell.LinwCrit.not_isCoord KRB58.crit_0m00_0mm1

/-- Representatives part7a. -/
def part7a : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![-1, 1, 1, -1], ![0, -1, -1, -1]),
  (![0, -1, -1, -1], ![0, -1, -1, -1]),
  (![0, -1, -1, 0], ![0, -1, -1, -1]),
  (![0, -1, 0, -1], ![0, -1, -1, -1]),
  (![0, -1, 0, 0], ![0, -1, -1, -1]),
  (![0, -1, 0, 1], ![0, -1, -1, -1]),
  (![0, -1, 1, 0], ![0, -1, -1, -1]),
  (![0, 0, -1, 1], ![0, -1, -1, -1]),
  (![-1, -1, -1, -1], ![0, -1, -1, 0]),
  (![-1, -1, -1, 0], ![0, -1, -1, 0]),
  (![-1, -1, -1, 1], ![0, -1, -1, 0]),
  (![-1, -1, 0, -1], ![0, -1, -1, 0]),
  (![-1, -1, 0, 0], ![0, -1, -1, 0]),
  (![-1, -1, 0, 1], ![0, -1, -1, 0]),
  (![-1, -1, 1, -1], ![0, -1, -1, 0]),
  (![-1, -1, 1, 0], ![0, -1, -1, 0]),
  (![-1, -1, 1, 1], ![0, -1, -1, 0]),
  (![-1, 0, -1, -1], ![0, -1, -1, 0]),
  (![-1, 0, -1, 0], ![0, -1, -1, 0]),
  (![-1, 0, -1, 1], ![0, -1, -1, 0]),
  (![-1, 1, -1, -1], ![0, -1, -1, 0]),
  (![-1, 1, -1, 0], ![0, -1, -1, 0]),
  (![-1, 1, -1, 1], ![0, -1, -1, 0]),
  (![0, -1, -1, -1], ![0, -1, -1, 0]),
  (![0, -1, -1, 0], ![0, -1, -1, 0])]

theorem part7a_length : part7a.length = 25 := rfl

theorem part7a_not_coord :
    ∀ p ∈ part7a, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part7a, List.forall_mem_cons]
  exact ⟨notCoord_m11m_0mmm, notCoord_0mmm_0mmm, notCoord_0mm0_0mmm, notCoord_0m0m_0mmm, notCoord_0m00_0mmm, notCoord_0m01_0mmm, notCoord_0m10_0mmm, notCoord_00m1_0mmm, notCoord_mmmm_0mm0, notCoord_mmm0_0mm0, notCoord_mmm1_0mm0, notCoord_mm0m_0mm0, notCoord_mm00_0mm0, notCoord_mm01_0mm0, notCoord_mm1m_0mm0, notCoord_mm10_0mm0, notCoord_mm11_0mm0, notCoord_m0mm_0mm0, notCoord_m0m0_0mm0, notCoord_m0m1_0mm0, notCoord_m1mm_0mm0, notCoord_m1m0_0mm0, notCoord_m1m1_0mm0, notCoord_0mmm_0mm0, notCoord_0mm0_0mm0, fun _ h => nomatch h⟩

/-- Representatives part7b. -/
def part7b : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, 0, -1], ![0, -1, -1, 0]),
  (![0, -1, 0, 0], ![0, -1, -1, 0]),
  (![0, -1, 0, 1], ![0, -1, -1, 0]),
  (![0, -1, 1, -1], ![0, -1, -1, 0]),
  (![0, -1, 1, 1], ![0, -1, -1, 0]),
  (![-1, -1, -1, -1], ![0, -1, -1, 1]),
  (![-1, -1, -1, 0], ![0, -1, -1, 1]),
  (![-1, -1, -1, 1], ![0, -1, -1, 1]),
  (![-1, -1, 0, -1], ![0, -1, -1, 1]),
  (![-1, -1, 0, 0], ![0, -1, -1, 1]),
  (![-1, -1, 0, 1], ![0, -1, -1, 1]),
  (![-1, -1, 1, -1], ![0, -1, -1, 1]),
  (![-1, -1, 1, 0], ![0, -1, -1, 1]),
  (![-1, -1, 1, 1], ![0, -1, -1, 1]),
  (![-1, 0, -1, -1], ![0, -1, -1, 1]),
  (![-1, 0, -1, 0], ![0, -1, -1, 1]),
  (![-1, 0, -1, 1], ![0, -1, -1, 1]),
  (![-1, 0, 0, 1], ![0, -1, -1, 1]),
  (![-1, 0, 1, 1], ![0, -1, -1, 1]),
  (![-1, 1, -1, -1], ![0, -1, -1, 1]),
  (![-1, 1, -1, 0], ![0, -1, -1, 1]),
  (![-1, 1, -1, 1], ![0, -1, -1, 1]),
  (![-1, 1, 0, 1], ![0, -1, -1, 1]),
  (![-1, 1, 1, 1], ![0, -1, -1, 1]),
  (![0, -1, -1, -1], ![0, -1, -1, 1])]

theorem part7b_length : part7b.length = 25 := rfl

theorem part7b_not_coord :
    ∀ p ∈ part7b, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part7b, List.forall_mem_cons]
  exact ⟨notCoord_0m0m_0mm0, notCoord_0m00_0mm0, notCoord_0m01_0mm0, notCoord_0m1m_0mm0, notCoord_0m11_0mm0, notCoord_mmmm_0mm1, notCoord_mmm0_0mm1, notCoord_mmm1_0mm1, notCoord_mm0m_0mm1, notCoord_mm00_0mm1, notCoord_mm01_0mm1, notCoord_mm1m_0mm1, notCoord_mm10_0mm1, notCoord_mm11_0mm1, notCoord_m0mm_0mm1, notCoord_m0m0_0mm1, notCoord_m0m1_0mm1, notCoord_m001_0mm1, notCoord_m011_0mm1, notCoord_m1mm_0mm1, notCoord_m1m0_0mm1, notCoord_m1m1_0mm1, notCoord_m101_0mm1, notCoord_m111_0mm1, notCoord_0mmm_0mm1, fun _ h => nomatch h⟩

/-- Representatives part7c. -/
def part7c : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  [(![0, -1, -1, 1], ![0, -1, -1, 1]),
  (![0, -1, 0, -1], ![0, -1, -1, 1]),
  (![0, -1, 0, 0], ![0, -1, -1, 1])]

theorem part7c_length : part7c.length = 3 := rfl

theorem part7c_not_coord :
    ∀ p ∈ part7c, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part7c, List.forall_mem_cons]
  exact ⟨notCoord_0mm1_0mm1, notCoord_0m0m_0mm1, notCoord_0m00_0mm1, fun _ h => nomatch h⟩

/-- The representatives of part 7. -/
def part7 : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  part7a ++ part7b ++ part7c

theorem part7_length : part7.length = 53 := rfl

theorem part7_not_coord :
    ∀ p ∈ part7, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [part7, List.forall_mem_append, and_assoc]
  exact ⟨part7a_not_coord, part7b_not_coord, part7c_not_coord⟩

end KRAgg7
