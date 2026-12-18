-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
import TiltedIsing.Impl.RG.GeneralFamilyCompactStaticSource
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRemainder
import Mathlib.Tactic

/-! # Scaled fast rows on the selected C.3 moving first step -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Grassmann Lozenge Packet3 Transfer

local instance packet6WitnessMovingC3FirstStepOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Select the exact-zero family and its weighted fast rows together.
The exponents are bounded below in units of the square root of the common
scale. Both covariance estimates apply to the kernel of the selected member. -/
theorem packet6_scaledFirstStepKeepC3
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ extExponent extBound support η pressure : ℝ,
      0 < extBound ∧ 0 < support ∧ 0 < η ∧ 0 < pressure ∧
      ∀ (c cap scaleCap parameterCap : ℝ), 0 ≤ c → 0 < cap → 0 < scaleCap → 0 < parameterCap →
        ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b),
          P.d ≤ cap ∧ s.val ≤ scaleCap ∧ s.val ≤ 1 ∧ b ≤ parameterCap ∧
          P.C.externalExponent ≤ extExponent ∧ P.C.externalMass ≤ extBound ∧
          (∀ _ : W.weights, η * Real.sqrt s.val ≤ P.C.rowExponent ∧
            η * Real.sqrt s.val ≤ P.C.externalExponent) ∧
          (∃ a₀ E : ℝ, η * Real.sqrt s.val ≤ a₀ ∧
            CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => P.C)
              (fun i => freeDimerPressure (P.K i).weights) c pressure P.C.scale P.C.ordinaryMass E
              a₀ P.C.externalMass P.C.rowMass) ∧
          (∃ envelope, ∀ i, (P.K i).envelope = envelope) ∧
          (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
            Summable (fun x => firstIntegrationSpatialWeight P.C.externalExponent x * row x) ∧
            ∀ i y x, ‖(P.K i).externalKernel y x‖ ≤ row x) ∧
          (∀ i y k, k ∈ momentumSquare →
            ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ P.C.ordinaryMass) ∧
          (∀ i y,
            Summable (fun x => firstIntegrationSpatialWeight (η * Real.sqrt s.val) x *
              ‖dressedSourceFastSpatialMatrixElement (P.fast i) y x‖) ∧
            firstStepPlanarWeightedNorm (η * Real.sqrt s.val)
              (dressedSourceFastSpatialMatrixElement (P.fast i) y) ≤ P.C.rowMass) := by
  obtain ⟨extExponent, extBound, support, η, pressure, hExtBound, hSupport, hη, hPressure, hClass⟩ :=
    physicalItem4_movingClassC3_at_scaleRate W
  refine ⟨extExponent, extBound, support, η, pressure, hExtBound, hSupport, hη, hPressure, ?_⟩
  intro c cap scaleCap parameterCap hc hcap hScaleCap hParameterCap
  obtain ⟨aCap, haCap, hclass⟩ := hClass c hc cap hcap
  let c₀ : {x : ℝ // 0 < x} := ⟨max c 1, one_pos.trans_le (le_max_right _ _)⟩
  let limit := min scaleCap aCap
  have hlimit : 0 < limit := lt_min hScaleCap haCap
  obtain ⟨d, hd, hdCap, hangle, hgeometry, L, packing, _⟩ :=
    staticFirstStepJointSource_uniform_of_externalInputs F.D W c₀
      (lt_min (mul_pos hSupport hlimit) (by norm_num : (0 : ℝ) < 1/2)) hexistence hparity
  let s : {x : ℝ // 0 < x} := ⟨d / support,div_pos hd hSupport⟩
  let b := min aCap parameterCap
  have hb : 0 < b := lt_min haCap hParameterCap
  have hs : s.val ≤ limit := (div_le_iff₀ hSupport).mpr (by
    simpa only [mul_comm] using hdCap.trans (min_le_left _ _))
  have hbs : b ≤ aCap := min_le_left ..
  obtain ⟨C, K, p, E, a₀, hClassScale, hscale, hExtExp, hExtMass, hRateAt, hFloor, hs₁, hspatial, hEnvelope, hExternalRow, hf⟩ :=
    hclass s (hs.trans (min_le_right _ _)) b hb hbs
  have hCd : C.scale = d := hscale.trans (by
    change support*(d / support) = d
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
  have hRate (i : W.weights) :
      η * Real.sqrt s.val ≤ C.rowExponent ∧ η * Real.sqrt s.val ≤ C.externalExponent :=
    ⟨hRateAt.trans (hspatial.row_exponent i), hRateAt.trans (hspatial.external_exponent i)⟩
  have hDcap : d ≤ cap := by rwa [← hCd]
  refine ⟨s, b, P, hDcap, hs.trans (min_le_left _ _), hs₁, min_le_right _ _,
    hExtExp, hExtMass, hRate, ⟨a₀, E, hRateAt, ?_⟩, hEnvelope, hExternalRow, ?_, ?_⟩
  · rw [hFloor] at hspatial
    exact hspatial
  · intro i y k hk
    exact hnorm i y k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  · intro i y
    have hEq : (K i).covariance.kernel y = dressedSourceFastSpatialMatrixElement (P.fast i) y :=
      funext (P.covariance_eq i y)
    obtain ⟨hSum, hMass⟩ := (K i).fastSpatialWeightedMass y
    rw [hEq] at hSum hMass
    have hLe (x : HexCoord) : firstIntegrationSpatialWeight (η * Real.sqrt s.val) x *
        ‖dressedSourceFastSpatialMatrixElement (P.fast i) y x‖ ≤
        firstIntegrationSpatialWeight C.rowExponent x *
          ‖dressedSourceFastSpatialMatrixElement (P.fast i) y x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hRate i).1 (Real.sqrt_nonneg _))
    have hSummable := hSum.of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hLe
    exact ⟨hSummable, (hSummable.tsum_le_tsum hLe hSum).trans hMass⟩

end TiltedIsing.Impl.RG.Weak51
