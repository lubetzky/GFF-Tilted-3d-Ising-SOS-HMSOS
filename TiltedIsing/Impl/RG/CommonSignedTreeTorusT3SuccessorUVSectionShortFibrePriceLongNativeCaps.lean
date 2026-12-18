-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFastKernelPremises

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Transfer Weak51 PhysicalT3Successor

/-- The rate of the planar shell witness used by the joint-member reserve producer. -/
@[expose] noncomputable def s8LongNativePlanarShellRate (support : {x : ℝ // 0 < x}) : ℝ :=
  Classical.choose (Classical.choose_spec (vacuumPlanar_memberScaleCaps_of_supportBound
    ⟨1 / 2, by norm_num, by norm_num⟩ support.val support.property 1 one_pos))

theorem s8LongNativePlanarShellRate_pos (support : {x : ℝ // 0 < x}) :
    0 < s8LongNativePlanarShellRate support := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hRate, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (vacuumPlanar_memberScaleCaps_of_supportBound
      ⟨1 / 2, by norm_num, by norm_num⟩ support.val support.property 1 one_pos))
  exact hRate

/-- Same-member long-native caps accompanying the stopped preflight. The line bound,
receiver coefficient and rate are chosen together, with analytic data at that rate. -/
structure S8SelectedLongNativeCaps {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : ℝ) : Prop where
  planarRate : Real.rpow 2 (1 / 4 : ℝ) * (8 * Real.sqrt 3 * S.H.val * S.κ.val) ≤
    s8LongNativePlanarShellRate S.support
  externalRate : ∀ _i : W.weights, S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
    S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent
  diagonal : ∃ M κline Ci Cg c₁ extBound : ℝ,
    0 < extBound ∧ S.P.C.externalMass ≤ extBound ∧
    pressure / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
      2 * (pressure / 32) ≤ pressure / 4 ∧
    0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < c₁ ∧ Ci ≤ c₁ ∧
    S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
    Real.rpow 2 (1 / 4 : ℝ) * (8 * Real.sqrt 3 * S.H.val * S.κ.val) ≤ κline ∧
    κline ≤ S.floorRate.val ∧
    ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
      (∀ (T : RGTorusShape) (twist : Fin 3 → ℂ),
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
            4 * extBound) ∧
      VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
        κline S.s.val Ci Cg) ∧
      Summable (fun x : ℤ × ℤ =>
        firstIntegrationSpatialWeight ((κline / Real.sqrt (Real.sqrt 2)) *
          Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
      ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
      4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2

end TiltedIsing.Impl.RG.Packet3
