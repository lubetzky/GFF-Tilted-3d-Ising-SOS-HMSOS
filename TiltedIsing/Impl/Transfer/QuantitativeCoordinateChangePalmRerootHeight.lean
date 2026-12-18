-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmSlopeUnconditional

import Mathlib.Tactic

/-!
# Reference height under Palm rerooting

The finite-difference identity for the rooted reference height, used in the mean-profile bridge
at the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

/-- Rerooting at physical displacement v subtracts the height at v from the whole reference
height field. This is the cocycle needed to transport the root slope to every physical site. -/
theorem physicalPalmReferenceHeight_reroot_cocycle
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v z : HexCoord)
    (hM : M ∈ physicalPalmSection) :
    physicalPalmReferenceHeight (physicalRerootMatching M v) z =
      physicalPalmReferenceHeight M (z + v) -
        physicalPalmReferenceHeight M v := by
  have hgraph := hM.1
  have hroot := hM.2
  unfold physicalPalmReferenceHeight
  rw [physicalRerootMatching_columnHeight M v (z + (1, 1)) hgraph hroot]
  have hz : z + (1, 1) + v = (z + v) + (1, 1) := by
    ext <;> simp <;> ring
  rw [hz]
  ring

/-! ### HELPER Statement — physical Palm reference-height cocycle

Lean statement, verbatim:

theorem physicalPalmReferenceHeight_reroot_cocycle
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v z : HexCoord)
    (hM : M ∈ physicalPalmSection) :
    physicalPalmReferenceHeight (physicalRerootMatching M v) z =
      physicalPalmReferenceHeight M (z + v) -
        physicalPalmReferenceHeight M v

- Proper graph Palm carrier: hM.
- Physical base displacement used for rerooting: v.
- Site at which the new rooted height is evaluated: z.
- The rerooted field is the old field translated by v and normalized to vanish at its new root:
  the conclusion.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
