-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember

/-! # Long-native history sum on the joint-member row package -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The long-native field of the corrected joint-member row package is the explicit physical
history sum on the same selected datum. The physical history-sum identity is the 
`uvSectionS8PhysicalRowsAt_longNative_eq_historySum`. -/
theorem uvSectionS8JointMemberRowsOfDatum_longNative_eq_historySum
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H : ℝ}
    {floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (keepDec : DecidablePred
      (fun p : TorusFirstTreesPlanarInput => UVSectionKeep (F.D.slice β) d.T 0 p))
    (t : Window) (k : ℕ) (j : FiniteVolumeJetIndex Γ[d.T]) :
    (uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum keepDec).longNative t (k + 1) j =
      uvSectionS8PhysicalLongNativeRowAt d.toPhysicalDatum t k j := by
  simp only [uvSectionS8JointMemberRowsOfDatum]

end TiltedIsing.Impl.RG.Packet3
