-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3ChartContinuity
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointSeries
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynRows
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointSignedKernel
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointFast
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointExteriorProfile
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointExteriorColumns
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalScaleClass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalExplicitMarkedRate
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import Mathlib.Tactic

/-! # Joint signed first-step continuity on the full-scale C3 family -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Weak51
open scoped Classical ENNReal Topology

local instance packetFiveC3JointFirstStepOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The signed first integration on the actual weight curve is continuous at every
fixed coefficient. The pressure and both common spatial rows belong to the same
 member, and the bound on the fast multiplier is uniform on that
member (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_c3SignedFirstStep_continuous_on_weightCurve_of_jointRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {ε : ConditionalRGDegreeParameter}
    (P : C3FirstStepMember W support s b) (pressure : C3FirstStepPressure P ε)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (common : HexCoord → ℝ) (hCommon : ∀ i, (P.K i).envelope = common)
    (row : HexCoord → ℝ) (hrow₀ : ∀ x, 0 ≤ row x)
    (hrow : Summable fun x => firstIntegrationSpatialWeight P.C.externalExponent x * row x)
    (hrowK : ∀ i y x, ‖(P.K i).externalKernel y x‖ ≤ row x)
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [Nonempty X]
    (i : X → W.weights) (y : X → DressedSourceParameter s.val b)
    (hw : Continuous fun x => coefficientRgLiquidWeightCoordinates (i x).val)
    (hχ : Continuous fun x : X × (ℝ × ℝ) =>
      physicalDispersionCutoff (sourceFastSetup (P.fast (i x.1)) (y x.1)) x.2)
    {A : ℝ} (hA : ∀ x k, k ∈ momentumSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast (i x)) (y x)) k‖ ≤ A) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∀ (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (sites : ℕ ≃ HexCoord) (I : Finset FieldOccurrence),
          Continuous fun x => movingFirstStepSignedKernel split (P.K (i x)) P.packingSize
            (P.packing (i x)) 1 sites (y x) I := by
  let i₀ := i (Classical.choice (inferInstance : Nonempty X))
  let C := P.C
  let c := 16 / ε.val
  have hc : 1 ≤ c := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  let E := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c)
  let a := min C.rowExponent C.externalExponent
  have hSpatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (P.K i).weights)
      c pressure.floor C.scale C.ordinaryMass E a C.externalMass C.rowMass :=
    ⟨⟨by positivity [zero_le_one.trans hc], pressure.positive, C.scale_pos, pressure.margin ⟨i₀⟩,
      pressure.pressure, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      zero_le_one.trans hc, lt_min C.rowExponent_pos C.externalExponent_pos,
      fun _ => min_le_left _ _, fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  let q := 2 * C.scale
  have hq : 0 < q := by dsimp [q]; positivity [C.scale_pos]
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith [C.scale_le_half]
  have hqSmall (j : W.weights) : q < firstIntegrationBoundaryScale j.val := by
    simpa only [q, C, P.scale_eq] using P.small j
  have hf (j : W.weights) (z : DressedSourceParameter s.val b) (x : HexCoord) :
      (P.K j).externalKernel z x =
        firstIntegrationExternalKernel j.val firstParametersProfile.toFun q 0 x := by
    rw [(P.K j).external_fourier, funext (P.external_eq j z)]
    symm
    simpa only [Fin.val_zero, pow_zero, one_mul] using
      firstStepFamily_periodicExternal_fourier j.val firstParametersProfile.support hq (hqSmall j) 0 x
  let Xw := coefficientRgLiquidWeightCoordinates '' W.weights
  let compactWeights : CompactSpace Xw := isCompact_iff_compactSpace.mp W.coordinates_compact
  letI firstCountableWeights : FirstCountableTopology Xw := inferInstance
  choose weight hMember hCoordinates using fun z : Xw => z.property
  let lift (j : W.weights) : Xw := ⟨coefficientRgLiquidWeightCoordinates j.val, mem_image_of_mem _ j.property⟩
  have hWeightExt (u v : LiquidHoneycombWeights) (ha : u.a = v.a) (hb : u.b = v.b)
      (hc : u.c = v.c) : u = v := by
    cases u
    cases v
    cases ha
    cases hb
    cases hc
    rfl
  have hLift (j : W.weights) : weight (lift j) = j.val :=
    hWeightExt _ _ (congrFun (hCoordinates (lift j)) 0) (congrFun (hCoordinates (lift j)) 1)
      (congrFun (hCoordinates (lift j)) 2)
  let f (z : Xw) := firstIntegrationExternalKernel (weight z) firstParametersProfile.toFun q 0
  have hwc : Continuous fun t => coefficientRgLiquidWeightCoordinates (weight t) :=
    continuous_subtype_val.congr (fun t => (hCoordinates t).symm)
  let y₀ : DressedSourceParameter s.val b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  obtain ⟨m, hm₀, hm, hcol⟩ :=
    coefficientRgExternalKernelFamily_weighted_majorant_of_ordinary weight f C.externalExponent_pos.le
      row hrow₀ hrow (fun t x => by simpa only [hf] using hrowK ⟨weight t, hMember t⟩ y₀ x)
  have hfc (x : HexCoord) : Continuous fun t => f t x :=
    coefficientRgExternalRows_continuous_of_weightCoordinates W weight hwc hMember hq
      (fun t => hqSmall ⟨weight t, hMember t⟩) 0 x
  obtain ⟨M, hM₀, hM, hprofile⟩ := coefficientRgExternalCommonProfile_majorant_of_compact
    weight f C.externalExponent m hm₀ hm hcol (restrictedExterior_continuous weight hwc f hfc)
    (fun t j hj => coefficientRgExternalKernelFamily_nonzero_of_separation (weight t)
      firstParametersProfile hq hq₁ (hqSmall ⟨weight t, hMember t⟩)
      (by simpa only [q, C, P.scale_eq, show (3 : ℝ) * (2 * P.d) = 6 * P.d by ring]
        using P.sep ⟨weight t, hMember t⟩) j hj)
  have hProfile (j : W.weights) (z : DressedSourceParameter s.val b) (x : HexCoord) :
      firstStepFamilyExternalCommonProfile (P.K j).weights ((P.K j).externalKernel z)
        C.externalExponent x ≤ M x := by
    rw [P.weight_eq, funext (hf j z)]
    simpa only [f, hLift] using hprofile (lift j) x
  let G (x : X) := sourceFastSetup (P.fast (i x)) (y x)
  have hμ (x : X) (k : ℝ × ℝ) : (G x).mu k = kasteleynSymbol (i x).val k :=
    by
      change (P.source (i x)).toDressedDispersionSourceData.chart.D.μ (physicalPlaneToComplex k) = _
      rw [P.source_eq]
      exact kasteleynBareDispersion_plane _ _
  have hμc : Continuous fun z : X × (ℝ × ℝ) => (G z.1).mu z.2 :=
    (fixedZeroJointBareSymbol (fun x => (i x).val) hw).congr (fun z => (hμ z.1 z.2).symm)
  have hFast (x : HexCoord) : Continuous fun t => (P.K (i t)).covariance.kernel (y t) x :=
    (fixedZeroFastNormalizedInverse_continuous (fun x => (i x).val) G hμ hμc hχ hA x).congr
      (fun t => ((P.covariance_eq (i t) (y t) x).trans
        (firstStepFamilyMoving_normalizedInverse (P.fast (i t)) (y t) x)).symm)
  have hExt (x : HexCoord) : Continuous fun t => (P.K (i t)).externalKernel (y t) x :=
    (coefficientRgExternalRows_continuous_of_weightCoordinates W (fun t => (i t).val) hw
      (fun t => (i t).property) hq (fun t => hqSmall (i t)) 0 x).congr
        (fun t => (hf (i t) (y t) x).symm)
  filter_upwards [coefficientRgFirstStepSignedKernel_continuous_uniform_of_commonRows
    hexistence hparity P.K F (hSpatial.unitDegree hc) i₀ (fun j => (hCommon j).trans (hCommon i₀).symm)
    M hM hM₀ hProfile i y (hw.congr (fun t => congrArg coefficientRgLiquidWeightCoordinates
      (P.weight_eq (i t)).symm)) hFast hExt] with β hβ
  intro hb ξ hξ split sites I
  refine (hβ hb ξ hξ split P.packingSize (P.packing i₀) sites I).congr ?_
  intro t
  exact congrFun (movingFirstStepSignedKernel_packing_independent split (P.K (i t)) P.packingSize
    P.packingSize (P.packing (i t)) (P.packing i₀) 1 sites (y t)) I

end TiltedIsing.Impl.RG.Packet3
