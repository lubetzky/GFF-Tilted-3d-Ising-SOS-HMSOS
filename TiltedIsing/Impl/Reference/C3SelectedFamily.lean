-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3TestedDensity
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.Reference.GMT17NativeShellProfile

/-! # On the selected charts -/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The native chart, using the same weight
and dressed parameter before and after the fixed-scale correction. -/
noncomputable def packet7C3SelectedChart
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) : AdaptedInfraredCutoffData :=
  physicalNativeShellChart (movingNativeChart (P.O i.1 i.2))

/-- The installed physical chart uses the same normalized scalar as the
reference run. -/
theorem packet7C3SelectedChart_profile
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (q : ℝ × ℝ) :
    (packet7C3SelectedChart P i).shell.chi q = GMT17Native.chartProfile (momentumNorm q) := by
  change GMT17NativeShell.unitProfile q = _
  exact (GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg q)).symm

/-- The estimates on the weight and dressed-parameter family
of the selected member. The constants are outside both indices. -/
def Packet7C3SelectedReferenceTargets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  Packet7C3NativeCouplingSelection (packet7C3SelectedChart P) ∧
    ∃ r rho, Packet7C3NativeOneSourceHalfRate (packet7C3SelectedChart P) r rho ∧
      Packet7C3NativeSignedDyadicCoefficient (packet7C3SelectedChart P) r rho

end TiltedIsing.Impl.Reference
