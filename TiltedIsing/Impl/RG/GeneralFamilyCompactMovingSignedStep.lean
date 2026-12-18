-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
public import TiltedIsing.Impl.RG.GeneralFamilyCompactMarkedNorm
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganizationNode
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.DressedDispersionFamilyFastRegularity
import Mathlib.Tactic

/-! # Signed moving first integration on actual coefficient slices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ENNReal NNReal

local instance generalFamilyCompactMovingSignedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The moving signed first step on prescribed compact weights.
The support factor is fixed before the admissible scale interval. -/
theorem generalFamilyCompactMovingSignedStep_onWeights_of_externalInputs
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ support : ℝ, 0 < support ∧
    ∀ cap : ℝ, 0 < cap →
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
        C.scale ≤ cap ∧ C.scale = support * s.val ∧
        0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
        (∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            ∀ y, MovingPhysicalGaussianReorganization F y) ∧
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
          ∀ θ : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
            β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
          (∀ (i : W.weights) (y : DressedSourceParameter s.val b)
            (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
            (∀ (ρ : ℝ≥0), ρ ≤ r →
              firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y) a c ρ ≤
                ENNReal.ofReal (B*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))) ∧
              ∀ J : Finset FirstSourceEdge,
                MovingFirstStepSignedSourceExpansion Q (K i) L T sites y r J) ∧
          ∀ (i : W.weights) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
            (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence),
            Continuous fun y => movingFirstStepSignedKernel Q (K i) L T 1 sites y S := by
  obtain ⟨_,_,support,_,_,hsupport,_,hclass⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap W c.property.le
  refine ⟨support,hsupport,?_⟩
  intro cap hcap
  obtain ⟨ε,hε,hcutoff⟩ := hclass cap hcap
  refine ⟨ε,hε,?_⟩
  intro s hs b hb hsmall
  obtain ⟨C,K,P₀,E,a₀,hcap',hscale,_,_,_,hspatial,_,_,hactual⟩ :=
    hcutoff s hs b hb hsmall
  obtain ⟨a,R,B,q,_,_,hR,hR₁,hB,hq,hbounds⟩ :=
    movingFirstStepBulkKernel_markedRate_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F.D c hc hspatial
  obtain ⟨R',hR',hsum⟩ :=
    coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
      hexistence hparity K F.D (hspatial.unitDegree hc)
  let r' : ℝ≥0 := ⟨R',hR'.le⟩
  let r := min R r'
  have hr : 0 < r := lt_min hR (by exact_mod_cast hR')
  let y₀ : DressedSourceParameter s.val b :=
    ⟨0, by
      have hz : physicalChartParameterNorm 0 = 0 := by simp [physicalChartParameterNorm]
      rw [hz]
      exact mul_nonneg hb.le s.property.le⟩
  have hfast (i : W.weights) (x : ℤ × ℤ) :
      Continuous fun y => (K i).covariance.kernel y x := by
    obtain ⟨Wt,hs',hb',_,_,_,_,_,hkernel,_,_,_,_⟩ := hactual i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hcontinuous,_,_⟩ :=
      (kasteleynMovingFastFamilyOf i.val Wt s b hb hs' hb').movingFastCovariance_initialScaleConclusion
    exact (hcontinuous x).congr fun y => (hkernel y x).symm
  have hext (i : W.weights) (y : DressedSourceParameter s.val b) :
      (K i).externalMultiplier y = (K i).externalMultiplier y₀ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,he,_,_,_⟩ := hactual i
    funext k
    exact (he y k).trans (he y₀ k).symm
  have hcont := coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
    hexistence hparity K F.D hc hspatial (fun _ => y₀) hfast hext
  refine ⟨C,K,a,r,B,q,hcap',hscale,hr,(min_le_left _ _).trans hR₁,hB,hq,?_,?_⟩
  · intro i
    obtain ⟨Wt,hs',hb',hzero,hbzero,houter,hscale',hw,hkernel,he,_,_,_⟩ := hactual i
    refine ⟨Wt,hs',hb',hzero,hbzero,houter,hscale',hw,hkernel,he,?_⟩
    intro y n ω q hchart hpositive interaction
    exact movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper
      (kasteleynMovingFastFamilyOf i.val Wt s b hb hs' hb') y ω q hchart hpositive interaction
  · filter_upwards [hbounds,hsum,hcont] with β hβbounds hβsum hβcont
    intro hβ θ Q
    let hθ := coefficientRgSlopeMemSlice F.range θ.property β
    refine ⟨?_,hβcont hβ θ.val hθ Q⟩
    intro i y L T sites
    constructor
    · intro ρ hρ
      exact hβbounds hβ θ.val hθ Q i y L T sites ρ (hρ.trans (min_le_left _ _))
    · intro J A hA S
      have hle : r ≤ r' := min_le_right _ _
      exact movingFirstStepSignedSourceExpansion_of_summable Q (K i) L T sites y R' J
        (hβsum hβ θ.val hθ Q i y L T sites J) A
        (fun e => (hA e).trans_le hle) S

/-- Marked rates, the signed source Taylor expansion, and continuity of the
signed coefficients use the same actual split at each family parameter.
The finite-mode Gaussian substitution is on the corresponding moving
covariance, with the same outer profile. Theorem 5.13 [`thm:bulk-first-step`]. -/
theorem generalFamilyCompactMovingSignedStep_of_externalInputs
    (F : Family) (hF : Admissible F) (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ r : ℝ, 0 < r ∧
      (∀ θ : F.K,
        (∀ w : LiquidHoneycombWeights, ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
            (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))‖ ≤ r →
          w ∈ W.weights) ∧
        Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
          (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))) r ⊆
          coefficientRgLogLiquidCoordinates '' W.weights) ∧
    ∃ support : ℝ, 0 < support ∧
    ∀ cap : ℝ, 0 < cap →
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
        C.scale ≤ cap ∧ C.scale = support * s.val ∧
        0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
        (∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            ∀ y, MovingPhysicalGaussianReorganization F y) ∧
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
          ∀ θ : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
            β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
          (∀ (i : W.weights) (y : DressedSourceParameter s.val b)
            (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
            (∀ (ρ : ℝ≥0), ρ ≤ r →
              firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y) a c ρ ≤
                ENNReal.ofReal (B*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))) ∧
              ∀ J : Finset FirstSourceEdge,
                MovingFirstStepSignedSourceExpansion Q (K i) L T sites y r J) ∧
          ∀ (i : W.weights) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
            (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence),
            Continuous fun y => movingFirstStepSignedKernel Q (K i) L T 1 sites y S := by
  obtain ⟨W,r,hr,hW⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes F.K hF.1
  exact ⟨W,r,hr,hW,
    generalFamilyCompactMovingSignedStep_onWeights_of_externalInputs F W c hc hexistence hparity⟩

end TiltedIsing.Impl.RG.Weak51

