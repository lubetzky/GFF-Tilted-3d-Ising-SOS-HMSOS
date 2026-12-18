-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeAfterFloor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign

/-! # The selected long-native binder from an all-orders carrier estimate -/

public section

open Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Pos" => {x : ℝ // 0 < x}

/-- The all-orders carrier estimate supplies exactly the long-native hypothesis
used by the final S-8 assembly. The remaining binder inputs retain the interface. -/
theorem uvSectionS8LongNativeInputAfterFloor_of_binder_and_allOrdersCarrierMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hCarrierMass : ∀ (S : S8Selection F W) (N : ℕ),
      ∃ (a : ℝ) (budget : ℝ≥0),
        a / (2 * Real.sqrt (24 * S.H.val)) =
          s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1 ∧
        ∀ᶠ β : ℝ in Filter.atTop,
          ∀ d : UVSectionS8JointMemberDatum F S.P β N S.H.val S.floorRate.val
            S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val,
          ∀ᶠ t in 𝓕,
            (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
              ENNReal.ofReal
                (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] S.κ.val S.ρ
                  (S.s.val / 2) j *
                  ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
              ENNReal.ofReal ((budget : ℝ) *
                coefficientRgMovingScale S.Cd.val S.cd.val β *
                Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
                  Real.sqrt (d.toPhysicalDatum.T.scale * (S.s.val / 2))))) :
    ∀ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p →
      S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget := by
  intro S p N lo hlo _hGuards _hStopped _hReceiver _hSite
  obtain ⟨a, budget, hRate, hMass⟩ := hCarrierMass S N
  have hAfter := uvSectionS8LongNativeInputAfterFloor_of_jointMember_allOrdersCarrierMass
    S N a budget hMass
  refine ⟨budget, ?_⟩
  rw [hRate] at hAfter
  exact hAfter

end TiltedIsing.Impl.RG.Packet3
