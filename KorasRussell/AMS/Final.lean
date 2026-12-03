-- Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
-- Other Mindset Lab, AMS formalization, session 4, file 4. Written by Claude Sonnet 5.5: the three forms of Abhyankar-Moh-Suzuki, unconditionally.
import KorasRussell.AMS.Core1
import KorasRussell.AMS.StdRep
import KorasRussell.AMS.Embed1C
import KorasRussell.AMS.Embed2C

/-!
# Abhyankar–Moh–Suzuki (characteristic 0), unconditional

`AMS.stdRepresentation_holds` (AMS_StdRep) gives `AMS.AMSEpimorphism` (AMS_Core1's
`epimorphism_of_stdRepresentation`), then `AMS.AMSLineEmbedding` (AMS_Embed1C) and `AMS.AMSEmbedding`
(AMS_Embed2C). The three propositions are those defined in AMS_Core1.
-/

universe u

namespace AMS

/-- **Abhyankar–Moh–Suzuki, epimorphism form (characteristic 0).** -/
theorem amsEpimorphism_holds : AMSEpimorphism.{u} :=
  epimorphism_of_stdRepresentation stdRepresentation_holds

/-- **Abhyankar–Moh–Suzuki, geometric embedding form (characteristic 0).** -/
theorem amsLineEmbedding_holds : AMSLineEmbedding.{u} :=
  lineEmbedding_of_epimorphism amsEpimorphism_holds

/-- **Abhyankar–Moh–Suzuki, algebraic embedding form (characteristic 0).** -/
theorem amsEmbedding_holds : AMSEmbedding.{u} :=
  embedding_of_lineEmbedding amsLineEmbedding_holds

end AMS
