-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepClass
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartSelection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalExplicitMarkedRate
import TiltedIsing.Impl.RG.GeneralFamilyCompactStaticSource
import Mathlib.Tactic

/-! # Full-scale C3 first-integration members -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance c3FirstStepMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The C3 fast family and its full-scale outer chart share the same
source data, parameter ball, and first-step kernel. -/
structure C3FirstStepMember (W : CoefficientRgCompactLiquidWeightSet)
    (support : ℝ) (s : {x : ℝ // 0 < x}) (b : ℝ) where
  d : ℝ
  d_pos : 0 < d
  d_eq : d = support*s.val
  angle : ∀ i : W.weights, d ≤ liquidRootAngle₁ i.val / 4
  packingSize : ℕ+
  packing : W.weights → Dimers.PlaneHoneycombMatching
  C : FirstStepFamilyConstants
  scale_eq : C.scale = d
  K : W.weights → FirstStepFamilyData (DressedSourceParameter s.val b) C
  source : W.weights → DressedSourceWitnessedData
  source_eq : ∀ i, (source i).toDressedDispersionSourceData = kasteleynDressedDispersionSourceDataC3 i.val
  hb : 0 < b
  hs : ∀ i, s.val ≤ dressedSourceFastScale (source i)
  hbScale : ∀ i, b ≤ dressedSourceFastScale (source i)
  O : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData
  small : ∀ i : W.weights, 2 * d < firstIntegrationBoundaryScale i.val
  sep : ∀ i : W.weights, 6 * d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖
  support_eq : ∀ i, firstStepFamilyMovingSupportConstant (source i) = support
  chart : ∀ i (z : DressedSourceParameter s.val b),
    S2PhysicalChart ⟨source i, s, b, hb, hs i, hbScale i⟩ z (O i z)
  exactZeroScale : ∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (source i)
  exactZeroRadius : ∀ i, b ≤ dressedDispersionFamilyExactZeroScale (source i)
  weight_eq : ∀ i : W.weights, (K i).weights = i.val
  covariance_eq : ∀ i (z : DressedSourceParameter s.val b) x,
    let G : DressedDispersionSourceFastFamily :=
      ⟨source i, s, b, hb, hs i, hbScale i⟩
    (K i).covariance.kernel z x = dressedSourceFastSpatialMatrixElement G z x
  external_eq : ∀ i z k, (K i).externalMultiplier z k =
    firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2*C.scale) k

/-- The physical fast family of the selected member. -/
@[expose] noncomputable def C3FirstStepMember.fast
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : C3FirstStepMember W support s b) (i : W.weights) : DressedDispersionSourceFastFamily :=
  ⟨P.source i, s, b, P.hb, P.hs i, P.hbScale i⟩

/-- The positive pressure floor and full-degree exterior margin used
by the absolute outer series on this member. -/
structure C3FirstStepPressure
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : C3FirstStepMember W support s b) (ε : ConditionalRGDegreeParameter) where
  floor : ℝ
  positive : 0 < floor
  pressure : ∀ i : W.weights, floor ≤ freeDimerPressure (P.K i).weights
  margin : Nonempty W.weights → firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * (16 / ε.val)) *
    Real.sqrt P.C.scale ≤ floor / 32

/-- Choose one moving pressure member and an order-zero marked budget for every
admitted parameter in every sufficiently cold slice. The planar estimates apply
to each split certificate of that slice. -/
theorem physicalPacketFive_c3MemberWithJointRows_of_externalInputs
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ support rate : ℝ, 0 < support ∧ 0 < rate ∧
    ∀ (ε : ConditionalRGDegreeParameter) (cap scaleParam : ℝ),
      0 < cap → 0 < scaleParam →
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b),
        s.val ≤ cap ∧ b ≤ scaleParam ∧
        (∃ A : ℝ, ∀ i y k, k ∈ momentumSquare →
          ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ A) ∧
        (∃ envelope : HexCoord → ℝ, ∀ i, (P.K i).envelope = envelope) ∧
        (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
          Summable (fun x => firstIntegrationSpatialWeight P.C.externalExponent x * row x) ∧
          ∀ i y x, ‖(P.K i).externalKernel y x‖ ≤ row x) ∧
        ∃ (_pressure : C3FirstStepPressure P ε) (a : {x : ℝ // 0 < x}) (Cd cd : ℝ),
          rate * Real.sqrt s.val ≤ a.val ∧ 0 < Cd ∧ 0 < cd ∧
          ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
          ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
          ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
            (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
          firstBulkSourceMarkedNorm
            (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤
              ENNReal.ofReal (coefficientRgMovingScale Cd cd β) := by
  obtain ⟨_, _, support, rate, floor, _, hSupport, hRate, hFloor, hclass⟩ :=
    Packet3.physicalItem4_movingClassC3_at_scaleRate W
  let lower := min (min (rate / 4) (1 / 4)) (floor / 96)
  have hLower : 0 < lower := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  refine ⟨support, lower, hSupport, hLower, ?_⟩
  intro ε cap scaleParam hcap hparam c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨aCap,haCap,hclass⟩ := hclass c.val c.property.le 1 one_pos
  let limit := min cap aCap
  have hlimit : 0 < limit := lt_min hcap haCap
  obtain ⟨d, hd, hdCap, hangle, hgeometry, L, packing, _⟩ :=
    staticFirstStepJointSource_uniform_of_externalInputs F W c
      (lt_min (mul_pos hSupport hlimit) (by norm_num : (0 : ℝ) < 1/2)) hexistence hparity
  let s : {x : ℝ // 0 < x} := ⟨d/support,div_pos hd hSupport⟩
  let b := min aCap scaleParam
  have hb : 0 < b := lt_min haCap hparam
  have hs : s.val ≤ limit := (div_le_iff₀ hSupport).mpr (by
    simpa only [mul_comm] using hdCap.trans (min_le_left _ _))
  have hbs : b ≤ aCap := min_le_left ..
  obtain ⟨C,K,p,_,a₀,_,hscale,_,_,hRate₀,hFloor₀,hs₁,hspatial,henvelope,hrow,hf⟩ :=
    hclass s (hs.trans (min_le_right _ _)) b hb hbs
  have hCd : C.scale = d := hscale.trans (by
    change support*(d/support) = d
    rw [mul_comm,div_mul_cancel₀ _ hSupport.ne'])
  choose Wt hfast hparam' hz hz' houter hsup hnorm hweight hcov hext _ _ _ using hf
  let fast (i : W.weights) := kasteleynMovingFastFamilyC3 i.val (Wt i) s b hb (hfast i) (hparam' i)
  let f (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    ⟨(fast i).source,s,b,hb,hz i,hz' i⟩
  obtain ⟨O,hO⟩ := movingNativeCharts_of_commonScale f s (fun _ => rfl) houter
  have hchart (i : W.weights) (z : DressedSourceParameter s.val b) : S2PhysicalChart (fast i) z (O i z) := by
    obtain ⟨h,_,hp,hD,hL,hA,hχ,_,_⟩ := hO i z
    exact ⟨h,hp,congrFun hD,hL,hA,hχ⟩
  have hboundary (i : W.weights) : 2 * d < firstIntegrationBoundaryScale i.val := by
    unfold firstIntegrationBoundaryScale
    have h := (hgeometry i).2
    rw [(firstIntegration_liquidRoot_norm i.val).1, (firstIntegration_liquidRoot_norm i.val).2,
      max_self] at h
    linarith
  let P : C3FirstStepMember W support s b :=
    { d := d
      d_pos := hd
      d_eq := (hCd.symm.trans hscale)
      angle := fun i => hangle i.val i.property
      packingSize := L
      packing := packing
      C := C
      scale_eq := hCd
      K := K
      source := fun i => kasteleynDressedDispersionSourceWithC3 i.val (Wt i)
      source_eq := fun _ => rfl
      hb := hb
      hs := hfast
      hbScale := hparam'
      O := O
      small := hboundary
      sep := fun i => (hgeometry i).1
      support_eq := fun i => mul_right_cancel₀ s.property.ne' ((hsup i).symm.trans hscale)
      chart := hchart
      exactZeroScale := hz
      exactZeroRadius := hz'
      weight_eq := hweight
      covariance_eq := hcov
      external_eq := hext }
  have hMultiplier (i : W.weights) (y : DressedSourceParameter s.val b) (k : ℝ × ℝ)
      (hk : k ∈ momentumSquare) :
      ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ C.ordinaryMass :=
    hnorm i y k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  obtain ⟨a,r,Cd,cd,_,_,_,_,hCd,hcd,ha,hbounds⟩ :=
    physicalItem4_markedRate_at_explicitRate hexistence hparity K F c hc hspatial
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
  let pressure : C3FirstStepPressure P ε :=
    ⟨p, hspatial.numerical.pressure_pos, hspatial.numerical.pressure,
      fun ⟨i⟩ => (mul_le_mul_of_nonneg_right (hspatial.numerical.external_cost i)
        (Real.sqrt_nonneg _)).trans hspatial.numerical.margin⟩
  refine ⟨s, b, P, hs.trans (min_le_left ..), min_le_right _ _, ⟨C.ordinaryMass, hMultiplier⟩,
    henvelope, hrow, pressure, a, Cd, cd, hRateFinal, hCd, hcd, ?_⟩
  filter_upwards [hbounds] with β hbound
  intro hβ ξ hξ Q i y sites
  simpa only [coefficientRgMovingScale, NNReal.coe_zero, add_zero] using
    hbound hβ ξ hξ Q i y L (packing i) sites 0 bot_le

end TiltedIsing.Impl.RG.Packet3
