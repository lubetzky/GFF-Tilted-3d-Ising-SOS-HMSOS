-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedWindowJoinOn

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped ENNReal

local instance preparedS8AlignmentOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- The prepared construction is aligned when its member is the selected
marked endpoint after transport along the moving scale equality. -/
theorem PacketFiveCanonicalPreparedAt.s8Aligned_of_selectedMember
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {β : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)
    (hy : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
    (coordinates : SourceCriticalCoordinates)
    (hm : let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb
            ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 ≤
              ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    {H εP Buv rate : ℝ} {Nseed NP : ℕ} {c C₀ Cr s₀ : ℝ}
    {R : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩ i.val
      H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (hκ : A.κ = S.κ.val) (hρ : A.ρ = S.ρ)
    (hd : A.d = coefficientRgMovingScale S.Cd S.cd β) :
    let T : Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F.D) hb
        (x := ξ.val.1) (y := ξ.val.2) (F.range ξ.property) i.val
        (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, coordinates⟩
    (hd ▸ A.member) = T → A.S8Aligned S hb ξ i sites := by
  intro T hMember
  exact ⟨hκ, hρ, hd, y, hy, coordinates, hm,
    (eqRec_heq hd A.member).symm.trans (heq_of_eq hMember)⟩

end TiltedIsing.Impl.RG.Packet3

end
