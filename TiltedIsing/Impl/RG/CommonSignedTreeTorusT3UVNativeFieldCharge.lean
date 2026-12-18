-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass

/-! # Charge of the original retained UV occurrences in chart labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

/-- Resolving the flavours of the original emitted slots preserves charge
balance in the chart labels. The white input tag is zero, while the white
chart label is odd. -/
theorem physicalT3_uvNativeEmittingLabels_balanced
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k d : ℕ}
    (h : PhysicalTorusOuterHistory J k d) (w : Fin (physicalT3OuterEmittedDegree h) → Fin 2) :
    InfraredBalancedLabels (fun i =>
      if (physicalT3OuterEmittingLabel h i).2 = 0 then jetWhiteLabel (w i)
      else jetBlackLabel (w i)) := by
  let c (i : Fin (physicalT3OuterEmittedDegree h)) := (physicalT3OuterEmittingLabel h i).2
  let α (i : Fin (physicalT3OuterEmittedDegree h)) :=
    if c i = 0 then jetWhiteLabel (w i) else jetBlackLabel (w i)
  have hEven (i : Fin (physicalT3OuterEmittedDegree h)) : (α i).val % 2 = 0 ↔ c i ≠ 0 := by
    by_cases hi : c i = 0 <;> simp [α, hi, jetWhiteLabel, jetBlackLabel]
  have hOdd (i : Fin (physicalT3OuterEmittedDegree h)) : (α i).val % 2 = 1 ↔ c i = 0 := by
    by_cases hi : c i = 0 <;> simp [α, hi, jetWhiteLabel, jetBlackLabel]
  change InfraredBalancedLabels α
  unfold InfraredBalancedLabels
  simp only [hEven, hOdd]
  exact (physicalT3_outerEmittedColour_balanced h).symm

end TiltedIsing.Impl.RG.Packet3
