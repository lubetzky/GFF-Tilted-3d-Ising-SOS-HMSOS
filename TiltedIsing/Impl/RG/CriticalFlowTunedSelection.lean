-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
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

/-! # Common rows of the pressure-certified packet member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Transfer
open scoped Classical ENNReal NNReal Topology

local instance packetFiveTunedPressureOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Select the packet member together with the two exact-zero scale guards
from its chart construction. Its pressure and signed marked expansion use
that same member and the canonical split. The exact-zero guards are
used by the deleted determinant and the good twist. Retain the common
fast envelope and exterior profile bounds from this construction for
the prescribed-zero weight curve (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_memberWithJointRows_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    ∃ support rate : ℝ, 0 < support ∧ 0 < rate ∧
    ∀ (ε : ConditionalRGDegreeParameter) (cap scaleParam : ℝ),
      0 < cap → 0 < scaleParam →
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap ∧ b ≤ scaleParam ∧
        (∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) ∧
        (∀ i, b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) ∧
        (∃ A : ℝ, ∀ i y k, k ∈ momentumSquare →
          ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ A) ∧
        (∃ envelope : HexCoord → ℝ, ∀ i, (P.K i).envelope = envelope) ∧
        (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
          Summable (fun x => firstIntegrationSpatialWeight P.C.externalExponent x * row x) ∧
          ∀ i y x, ‖(P.K i).externalKernel y x‖ ≤ row x) ∧
        ∃ (_pressure : VacuumPacketOneOuterPressure P ε)
          (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
        rate * Real.sqrt s.val ≤ a.val ∧ 0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
        ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
          ∃ hβ : β ∈ D.betaRange, ∀ θ : F.K,
            let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ θ.val
              (coefficientRgSlopeMemSlice F.range θ.property β))
            ∀ (i : W.weights) (z : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
              (∀ (ρ : ℝ≥0), ρ ≤ r →
                firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
                  (P.packing i) sites z) a c ρ ≤
                  ENNReal.ofReal (B*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))) ∧
              ∀ J : Finset FirstSourceEdge, MovingFirstStepSignedSourceExpansion
                Q (P.K i) P.packingSize (P.packing i) sites z r J := by
  obtain ⟨_, _, support, rate, floor, _, hSupport, hRate, hFloor, hclass⟩ :=
    Packet3.physicalItem4_movingClass_at_scaleRate W
  obtain ⟨capFast, _, hCapFast, _, hFastRows⟩ :=
    coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff W
  let lower := min (min (rate / 4) (1 / 4)) (floor / 96)
  have hLower : 0 < lower := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  refine ⟨support, lower, hSupport, hLower, ?_⟩
  intro ε cap scaleParam hcap hparam c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨aCap,haCap,hclass⟩ := hclass c.val c.property.le 1 one_pos
  let limit := min cap (min aCap capFast)
  have hlimit : 0 < limit := lt_min hcap (lt_min haCap hCapFast)
  obtain ⟨d,hd,hdCap,hangle,L,packing,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hgeometry,_,_,_⟩ :=
    generalFamilyCompactFirstStep_onWeights_of_externalInputs F hF ε W
      (mul_pos hSupport hlimit) hexistence hparity hbulk
  let s : {x : ℝ // 0 < x} := ⟨d/support,div_pos hd hSupport⟩
  let b := min (min aCap capFast) scaleParam
  have hb : 0 < b := lt_min (lt_min haCap hCapFast) hparam
  have hs : s.val ≤ limit := (div_le_iff₀ hSupport).mpr (by
    simpa only [mul_comm] using hdCap.trans (min_le_left _ _))
  have hbs : b ≤ aCap := (min_le_left ..).trans (min_le_left ..)
  obtain ⟨C,K,p,_,a₀,_,hscale,_,_,hRate₀,hFloor₀,hs₁,hspatial,henvelope,hrow,hf⟩ :=
    hclass s (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) b hb hbs
  have hCd : C.scale = d := hscale.trans (by
    change support*(d/support) = d
    rw [mul_comm,div_mul_cancel₀ _ hSupport.ne'])
  choose Wt hfast hparam' hz hz' houter hsup hweight hcov hext _ _ _ using hf
  let fast (i : W.weights) := kasteleynMovingFastFamilyOf i.val (Wt i) s b hb (hfast i) (hparam' i)
  let f (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    ⟨(fast i).source,s,b,hb,hz i,hz' i⟩
  obtain ⟨O,hO⟩ := movingNativeCharts_of_commonScale f s (fun _ => rfl) houter
  have hchart (i : W.weights) (z : DressedSourceParameter s.val b) : S2PhysicalChart (fast i) z (O i z) := by
    obtain ⟨h,_,hp,hD,hL,hA,hχ,_,_⟩ := hO i z
    exact ⟨h,hp,congrFun hD,hL,hA,hχ⟩
  have hboundary (i : W.weights) : 2*d < firstIntegrationBoundaryScale i.val := by
    unfold firstIntegrationBoundaryScale
    have h := (hgeometry i).2
    rw [(firstIntegration_liquidRoot_norm i.val).1, (firstIntegration_liquidRoot_norm i.val).2,max_self] at h
    linarith
  let cut (i : W.weights) : TorusFirstStepCutoff :=
    ⟨firstParametersCutoff i.val d hd (hangle i.val i.property), firstParametersProfile,
      firstParametersCutoff_usesProfile i.val d hd (hangle i.val i.property),
      (by change d < firstIntegrationBoundaryScale i.val; linarith [hboundary i]),
      hboundary i, hdCap.trans (min_le_right _ _)⟩
  let P : VacuumPacketOneMember W support s b :=
    { d := d
      d_pos := hd
      d_eq := (hCd.symm.trans hscale)
      angle := fun i => hangle i.val i.property
      packingSize := L
      packing := packing
      C := C
      scale_eq := hCd
      K := K
      Wt := Wt
      hb := hb
      hs := hfast
      hbScale := hparam'
      O := O
      cut := cut
      cut_eq := fun _ => rfl
      profile_eq := fun _ => rfl
      small := hboundary
      inside := fun i => by linarith [(hgeometry i).2]
      sep := fun i => (hgeometry i).1
      support_eq := fun i => mul_right_cancel₀ s.property.ne' ((hsup i).symm.trans hscale)
      chart := hchart
      weight_eq := hweight
      covariance_eq := hcov
      external_eq := hext }
  obtain ⟨A, _, _, _, _, _, _, _, _, _, hA⟩ := hFastRows s
    (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) b hb
    ((min_le_left _ _).trans (min_le_right _ _))
  have hMultiplier : ∀ i y k, k ∈ momentumSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ A := by
    intro i y k hk
    obtain ⟨V, hs', hb', _, _, _, _, hB, _⟩ := hA i.val i.property
    let G := kasteleynMovingFastFamilyOf i.val V s b hb hs' hb'
    have hSame : sourceFastSetup (P.fast i) y = sourceFastSetup G y :=
      sourceFastSetup_eq_of_chart_eq rfl rfl rfl
    rw [hSame]
    exact hB y k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  obtain ⟨a,R,B,q,_,_,hR,hR₁,hB,hq,ha,hbounds⟩ :=
    physicalItem4_markedRate_at_explicitRate hexistence hparity K F.D c hc hspatial
  have hSqrt₀ := Real.sqrt_nonneg s.val
  have hSqrt₁ : Real.sqrt s.val ≤ 1 := (Real.sqrt_le_sqrt hs₁).trans_eq Real.sqrt_one
  have hRateFinal : lower * Real.sqrt s.val ≤ a.val := by
    rw [ha, hFloor₀]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine le_min ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (le_min ?_ ?_)) ?_
    · have h := mul_le_mul_of_nonneg_right (show lower ≤ rate / 4 from
          (min_le_left _ _).trans (min_le_left _ _)) hSqrt₀
      linarith
    · have h := mul_le_mul_of_nonneg_right (show lower ≤ 1 / 4 from
          (min_le_left _ _).trans (min_le_right _ _)) hSqrt₀
      linarith
    · have h := mul_le_mul_of_nonneg_right (show lower ≤ floor / 96 from min_le_right _ _) hSqrt₀
      have hh := mul_le_mul_of_nonneg_left hSqrt₁ (by positivity : 0 ≤ floor / 96)
      linarith
  obtain ⟨R',hR',hsum⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K F.D (hspatial.unitDegree hc)
  let r' : ℝ≥0 := ⟨R',hR'.le⟩
  let r := min R r'
  have hr : 0 < r := lt_min hR (by exact_mod_cast hR')
  let pressure : VacuumPacketOneOuterPressure P ε :=
    ⟨p,hspatial.numerical.pressure_pos,hspatial.numerical.pressure,
      fun ⟨i⟩ => (mul_le_mul_of_nonneg_right (hspatial.numerical.external_cost i)
        (Real.sqrt_nonneg _)).trans hspatial.numerical.margin⟩
  refine ⟨s,b,P,hs.trans (min_le_left _ _),min_le_right _ _,hz,hz',⟨A, hMultiplier⟩,henvelope,hrow,pressure,a,r,B,q,hRateFinal,hr,
    (min_le_left _ _).trans hR₁,hB,hq,?_⟩
  filter_upwards [hbounds,hsum,hF.2.2.1] with β hbounds hsum hβ
  intro D
  refine ⟨hβ,?_⟩
  intro θ Q i z sites
  let hθ := coefficientRgSlopeMemSlice F.range θ.property β
  refine ⟨?_,?_⟩
  · intro ρ hρ
    exact hbounds hβ θ.val hθ Q i z L (packing i) sites ρ (hρ.trans (min_le_left _ _))
  · intro J X hX S
    exact movingFirstStepSignedSourceExpansion_of_summable Q (K i) L (packing i) sites z R' J
      (hsum hβ θ.val hθ Q i z L (packing i) sites J) X
      (fun e => (hX e).trans_le (min_le_right _ _)) S

end TiltedIsing.Impl.RG.Weak51

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Weak51
open scoped Classical ENNReal Topology

local instance packetFiveJointFirstStepOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The signed first integration on the actual weight curve is continuous at every
fixed coefficient. The pressure and both common spatial rows belong to the same
 member, and the bound on the fast multiplier is uniform on that
member (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_signedFirstStep_continuous_on_weightCurve_of_jointRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {ε : ConditionalRGDegreeParameter}
    (P : VacuumPacketOneMember W support s b) (pressure : VacuumPacketOneOuterPressure P ε)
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
    kasteleynBareDispersion_plane _ _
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
