-- Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679)
import KorasRussell.Cert.KRAgg1
import KorasRussell.Cert.KRAgg2
import KorasRussell.Cert.KRAgg3
import KorasRussell.Cert.KRAgg4
import KorasRussell.Cert.KRAgg5
import KorasRussell.Cert.KRAgg6
import KorasRussell.Cert.KRAgg7
import KorasRussell.Cert.KRAgg8

/-!
# Koras–Russell LINW: the critical representatives are not coordinates

`linwCritReps` is the list of the 483 representatives `(l0, l1)` of the census classes of LINW
(`a = l0·(x, y, z, t) + w·(l1·(x, y, z, t))`, `l0, l1 ∈ {-1, 0, 1}⁴`) that have a critical point on
`X × A¹`, as produced by `classes.py` (528 classes, 45 of them without a critical point).
`linw_critical_reps_not_coord` says that none of them is a coordinate of `X × A¹` over `ℂ`.
The list's link to the census (that it is exactly the set of representatives of those 483 classes, and
that every member of a class has a critical point by `KorasRussell.LinwCrit.orbit_not_isCoord` and
`KorasRussell.LinwCrit.zflip`) is the census computation, not a Lean statement.
-/

noncomputable section

namespace KRFinal

/-- The representatives of the 483 census classes of LINW with a critical point. -/
def linwCritReps : List ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  KRAgg1.part1 ++ KRAgg2.part2 ++ KRAgg3.part3 ++ KRAgg4.part4 ++ KRAgg5.part5 ++ KRAgg6.part6 ++ KRAgg7.part7 ++ KRAgg8.part8

theorem linwCritReps_length : linwCritReps.length = 483 := by
  simp only [linwCritReps, List.length_append, KRAgg1.part1_length, KRAgg2.part2_length, KRAgg3.part3_length, KRAgg4.part4_length, KRAgg5.part5_length, KRAgg6.part6_length, KRAgg7.part7_length, KRAgg8.part8_length]

theorem linw_critical_reps_not_coord :
    ∀ p ∈ linwCritReps, ¬ KorasRussell.IsCoord (KorasRussell.linw p.1 p.2) := by
  simp only [linwCritReps, List.forall_mem_append, and_assoc]
  exact ⟨KRAgg1.part1_not_coord, KRAgg2.part2_not_coord, KRAgg3.part3_not_coord, KRAgg4.part4_not_coord, KRAgg5.part5_not_coord, KRAgg6.part6_not_coord, KRAgg7.part7_not_coord, KRAgg8.part8_not_coord⟩

end KRFinal
