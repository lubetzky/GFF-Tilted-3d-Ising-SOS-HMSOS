-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLegNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
import Mathlib.Tactic

/-! # The emitting vertex of a tuple history and the emitting label of its assigned history

The emitting vertex `UVNativeTupleHistory.emitter` of an emitted slot is the pair of the site of the
emitting label and the colour flag, and the normalized pinned leg at that vertex is the pinned leg of
the label divided by its volume factor. This links the leg of the tuple lemma
(`uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass`, a function of the emitting vertex) to
the pinned mass of one native field row (`uvNativeFieldHistoryRow_pinned_le`, a function of the
emitting label). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Z[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

theorem uvTupleEmitter_eq_label {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J} (h : UVNativeTupleHistory P) (i : Fin h.degree)
    (u : Fin h.degree → Fin (2 * 1)) :
    (h.emitter i).2 =
      (rgBerezinCoordinateIndex T (physicalT3OuterEmittingLabel (h.assign (n := 1) u) i).1,
        decide ((physicalT3OuterEmittingLabel (h.assign (n := 1) u) i).2 = 0)) := rfl

/-- The normalized pinned leg at the emitting vertex of a tuple history. -/
theorem uvPinnedLegNorm_emitter {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J} (h : UVNativeTupleHistory P) (i : Fin h.degree)
    (u : Fin h.degree → Fin (2 * 1)) :
    uvPinnedLegNorm G S O ix cut r (h.emitter i).2 =
      uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel (h.assign (n := 1) u) i) /
        uvSlotKappa T (physicalT3OuterEmittingLabel (h.assign (n := 1) u) i).2 := by
  rw [uvTupleEmitter_eq_label h i u]
  exact uvPinnedLegNorm_label G S O ix cut r _

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
