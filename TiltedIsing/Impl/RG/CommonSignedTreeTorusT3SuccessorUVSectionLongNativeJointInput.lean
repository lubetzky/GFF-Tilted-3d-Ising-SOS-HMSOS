-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeJointMember
import Mathlib.Tactic

/-! # Long-native consumer input on the selected joint-member domain -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The all-orders carrier mass on the datum gives the consumer's long-native input with its
physical row family, receiver radius, order shift, and output rate. -/
theorem uvSectionS8LongNativeInput_of_jointMember_allOrdersCarrierMass
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (F : Family) (P : VacuumPacketOneMember W support s b)
    (Nseed : ℕ) (H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ a budget : ℝ)
    (hρ : 0 < ρ) (hCd : 0 ≤ Cd) (hbudget : 0 ≤ budget)
    (hCarrierMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ᶠ t in 𝓕,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] κ ρ (s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (s.val / 2))))) :
    LongNativeInput P
      (fun β (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) =>
          d.toPhysicalDatum.T)
      (fun _ d => uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum)
      κ ρ Cd cd (a / (2 * Real.sqrt (24 * H))) budget := by
  let Data : ℝ → Type := fun β =>
    UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap
  let datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F.D.slice β) P β :=
    fun _ d => d.toPhysicalDatum
  have hPhysicalMass := uvSectionS8PhysicalLongNativeMass_of_jointMember_allOrdersCarrierMass
    F P Nseed H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ a budget hCarrierMass
  exact uvSectionS8LongNativeInput_of_uniform_carrierMass P
    (fun β => F.D.slice β) Data datum κ ρ Cd cd a H budget hρ hCd hbudget hPhysicalMass

end TiltedIsing.Impl.RG.Packet3
