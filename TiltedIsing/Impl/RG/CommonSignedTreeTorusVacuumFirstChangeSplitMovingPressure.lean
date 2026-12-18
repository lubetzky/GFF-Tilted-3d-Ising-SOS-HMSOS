-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import Mathlib.Tactic

/-! # with a retained outer pressure certificate -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Transfer
open scoped Classical ENNReal NNReal Topology

local instance vacuumPacketOnePressureOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The positive pressure floor and full-degree exterior margin used
by the absolute outer series on this member. -/
structure VacuumPacketOneOuterPressure
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (ε : ConditionalRGDegreeParameter) where
  floor : ℝ
  positive : 0 < floor
  pressure : ∀ i : W.weights, floor ≤ freeDimerPressure (P.K i).weights
  margin : Nonempty W.weights → firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * (16 / ε.val)) *
    Real.sqrt P.C.scale ≤ floor / 32

/-- A positive outer exponent cap may depend on the selected kernel
data and its pressure certificate, before choosing any temperature. -/
abbrev VacuumPacketOneSpatialCap (W : CoefficientRgCompactLiquidWeightSet) :=
  ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} {ε : ConditionalRGDegreeParameter}
    (P : VacuumPacketOneMember W support s b), VacuumPacketOneOuterPressure P ε → {x : ℝ // 0 < x}

/-- Select the cutoff, fast and marked input after the
geometric support has fixed the admissible caps. Every positive
cap on scale and parameter can be combined with the selector.
The full-degree exterior pressure margin is carried with the same data.
The signed expansion and the cold marked rate use the canonical split. -/
theorem generalFamilyVacuumPacketOneMemberWithPressure_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    ∃ support > (0 : ℝ), ∀ (ε : ConditionalRGDegreeParameter) (cap scaleParam : ℝ),
      0 < cap → 0 < scaleParam →
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap ∧ b ≤ scaleParam ∧
        ∃ (_pressure : VacuumPacketOneOuterPressure P ε)
          (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
        0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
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
  obtain ⟨_,_,support,_,_,hSupport,_,hclass⟩ :=
    coefficientRgKasteleynMovingClass_uniform_support_before_degree W
  refine ⟨support,hSupport,?_⟩
  intro ε cap scaleParam hcap hparam c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨aCap,haCap,hclass⟩ := hclass c.val c.property.le 1 one_pos
  let limit := min cap aCap
  have hlimit : 0 < limit := lt_min hcap haCap
  obtain ⟨d,hd,hdCap,hangle,L,packing,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hgeometry,_,_,_⟩ :=
    generalFamilyCompactFirstStep_onWeights_of_externalInputs F hF ε W
      (mul_pos hSupport hlimit) hexistence hparity hbulk
  let s : {x : ℝ // 0 < x} := ⟨d/support,div_pos hd hSupport⟩
  let b := min aCap scaleParam
  have hb : 0 < b := lt_min haCap hparam
  have hs : s.val ≤ limit := (div_le_iff₀ hSupport).mpr (by
    simpa only [mul_comm] using hdCap.trans (min_le_left _ _))
  have hbs : b ≤ aCap := min_le_left _ _
  obtain ⟨C,K,p,_,_,_,hscale,_,_,_,hspatial,_,_,hf⟩ :=
    hclass s (hs.trans (min_le_right _ _)) b hb hbs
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
  obtain ⟨a,R,B,q,_,_,hR,hR₁,hB,hq,hbounds⟩ :=
    movingFirstStepBulkKernel_markedRate_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F.D c hc hspatial
  obtain ⟨R',hR',hsum⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K F.D (hspatial.unitDegree hc)
  let r' : ℝ≥0 := ⟨R',hR'.le⟩
  let r := min R r'
  have hr : 0 < r := lt_min hR (by exact_mod_cast hR')
  let pressure : VacuumPacketOneOuterPressure P ε :=
    ⟨p,hspatial.numerical.pressure_pos,hspatial.numerical.pressure,
      fun ⟨i⟩ => (mul_le_mul_of_nonneg_right (hspatial.numerical.external_cost i)
        (Real.sqrt_nonneg _)).trans hspatial.numerical.margin⟩
  refine ⟨s,b,P,hs.trans (min_le_left _ _),min_le_right _ _,pressure,a,r,B,q,hr,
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

