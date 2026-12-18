-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonCallback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRegular
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRegularVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportUVVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumComponents
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsExplicitRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedWinding

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

local instance s8ExplicitComparisonGuardOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The comparison scale and outer bounds at the explicit UV spatial cap. The
pressure lower bound indexes the UV Taylor preflight. -/
structure S8SelectedExplicitComparisonCaps {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (p : {x : ℝ // 0 < x}) {lo extBound ρW : ℝ} (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρW : 0 < ρW)
    (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val) : Prop where
  uvScale : S.s.val ≤ (physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports_uniformE_explicitRate
    F W S.ε hL hP S.support.property hlo p.property hFree).choose
  outer : VacuumPlanarMemberOuterCap S.P.C S.markDegree.val p.val
  spatial : S.A.val ≤ min (min (min S.P.C.externalExponent S.P.C.rowExponent) 1 / 2)
    (p.val / 48) / 2
  vacuumScale : S.s.val ≤ (physicalT3_nativeUVVacuum_on_member
    F.D hL hP W S.support.property S.H.property hlo).choose
  kineticScale : S.s.val ≤ (physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound
    S.support.val S.H.val lo (2 * lo) S.support.property S.H.property hlo).choose
  berezinScale : S.s.val ≤ (physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound
    S.support.val S.support.property).choose
  windingScale : S.s.val ≤ (physicalT3_uvSmoothAlternatingWindingAt_on_alignedMember_of_caps
    F.D W hL hP S.support.property S.H.property hlo hExt hρW).choose
  lengthScale : S.s.val ≤ (physicalFieldBarePlanarSmoothChart_lengthMass_of_memberCaps
    F.D W hL hP S.support.property hExt hρW).choose
  externalMass : S.P.C.externalMass ≤ extBound
  degree : 2 ≤ ρW

/-- The stopped sampled reserve at the calculus constants that fix the winding degree. -/
@[expose] def S8SelectedStoppedSampledReserveAt {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (lo I : ℝ) (C : JetFlowConstants) : Prop :=
  ∃ (cap e κ cPlanar : ℝ),
    0 < cap ∧ S.s.val ≤ cap ∧ 0 < e ∧
    C.κ ≤ S.κ.val ∧ 2 * C.ρ ≤ S.ρ ∧ Real.sqrt 2 * C.κ ≤ κ ∧
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
    0 < cPlanar ∧ lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ ∧
    50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ ∧
    ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
      let D := physicalNativeShellChart (movingNativeChart (S.P.O i y))
      let D' := criticalHalfCutoff D
      ∀ (z : ℕ → ℝ), z 0 = 0 → (∀ k, |z k| ≤ e) →
      ∀ j, SourceRGShellBounds D j κ C.c₁ cPlanar
        (criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
          z (criticalCumulativeNormalization z) false j)

end TiltedIsing.Impl.RG.Packet3
