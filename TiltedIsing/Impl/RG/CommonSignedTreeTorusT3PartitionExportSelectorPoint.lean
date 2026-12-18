-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonFrame

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- Equip the returned comparison frame with the selected member and the
canonical enumeration of its finite jet coordinates. -/
@[expose] noncomputable def S8SelectorPoint.ofComparisonFrame
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b)
    (htuned : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
    (sites : ℕ ≃ HexCoord) {T : RGTorusShape} (hT : T ∈ (F.D.slice β).tori)
    {N : ℕ} (hN : N ≤ T.scale) (hShape : rgTorusShapeNorm T ≤ S.H.val)
    (G : CoefficientRgSampledPhysicalGrid T) (hUnit : IsUnitTwist G.twist)
    (frame : LastModeMovingCoordinates T G.twist)
    (hf : frame.family = S.P.fast i)
    (hMember : (hf ▸ frame.member :
      DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y) :
    S8SelectorPoint S N β :=
  ⟨hβ, ξ, i, y, htuned, sites, T, hT, hN, hShape, G, hUnit, frame, hf, hMember,
    Fintype.card (JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)),
    (Fintype.equivFin _).symm⟩

end TiltedIsing.Impl.RG.Packet3

end
