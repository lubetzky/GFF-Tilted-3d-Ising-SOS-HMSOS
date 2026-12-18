-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelector
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped ENNReal

local instance preparedS8WindowOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- The S-8 receiving-window export supplies the canonical request for a
slope in the S-8 family, when the canonical trajectory uses that exact
marked endpoint and the receiving weights agree. -/
theorem PacketFiveCanonicalPreparedAt.hasWindows_of_s8NativeWindowsAt
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {β : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)
    (coordinates : SourceCriticalCoordinates)
    {H εP Buv rate : ℝ} {Nwin Nseed NP : ℕ} {c C₀ Cr s₀ : ℝ}
    {R : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩ i.val
      H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (hSize : Nwin ≤ Nseed) (hShape : H ≤ S.H.val)
    (hκ : A.κ = S.κ.val) (hρ : A.ρ = S.ρ)
    (hd : A.d = coefficientRgMovingScale S.Cd S.cd β)
    (hm : let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb ξ.val hξ)
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 ≤
              ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)) :
    let T : Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F.D) hb
        (x := ξ.val.1) (y := ξ.val.2) (F.range ξ.property) i.val
        (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, coordinates⟩
    HEq A.member T →
    S8NativeWindowsAt hb ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top) Nwin Buv rate →
    A.HasWindows := by
  intro T hMember hWindows
  obtain ⟨d, member, κ, ρ, hκ₀, hρ₀, vacuum, response, hC, hs, hr, huv, hshell, hlim, hn⟩ := A
  dsimp only at hκ hρ hd hMember
  subst d κ ρ
  have hMemberEq := eq_of_heq hMember
  subst member
  intro U hU hN hUShape G hUnit
  exact hWindows hU (hSize.trans hN) (hUShape.trans hShape) G hUnit

end TiltedIsing.Impl.RG.Packet3
