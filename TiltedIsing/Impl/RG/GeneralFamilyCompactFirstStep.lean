-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactStaticSource
import TiltedIsing.Impl.RG.GeneralFamilyOrderedSource
import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import Mathlib.Tactic

/-! # The actual bulk first integration on a compact slope neighborhood

Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]. The packing is fixed at each chart weight.
The numerical reserves precede temperature and the choice of chart weight.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ENNReal NNReal Topology

local instance generalFamilyCompactFirstStepOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The compact bulk first step on prescribed weights, with a cap
that can also be used by the moving and torus charts. -/
theorem generalFamilyCompactFirstStep_onWeights_of_externalInputs
    (F : Family) (hF : Admissible F) (ε : ConditionalRGDegreeParameter)
    (W : CoefficientRgCompactLiquidWeightSet) {cap : ℝ} (hcap : 0 < cap)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (d : ℝ) (hd : 0 < d), d ≤ min cap (1/2) ∧
    ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
    ∃ (L : ℕ+) (T : W.weights → Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C q : ℝ) (s κ : {x : ℝ // 0 < x}) (η : ℝ),
      0 < R ∧ R ≤ 1 ∧ 1 ≤ C ∧ 0 < q ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      (∀ i : W.weights,
        6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
        4*d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi) ∧
      Tendsto (initialEndpoint_initialBudget s.val η C q) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ θ : F.K,
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
        β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
      ∀ (i : W.weights) (twist : Fin 3 → ℂ), (∀ k, ‖twist k‖ = 1) →
        let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
        let δ := C*Real.exp (-q*Real.rpow β (2/5))
        GeneralFamilyFirstStepAt Q L (T i) D firstParametersProfile c a R δ C
          (initialEndpoint_initialBudget s.val η C q β) ε s κ twist ∧
        ∀ (ρ : ℝ≥0), (ρ : ℝ) ≤ R →
          FirstBulkAbsoluteTaylorAt Q L (T i) D firstParametersProfile.toFun d c a ρ
            (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist ∧
          ∀ (m : ℕ) (e : FirstSourceEdge) (J : Finset FirstSourceEdge)
            (sites : ℕ ≃ HexCoord) (window : Finset HexVertex),
          let K := firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L (T i) D firstParametersProfile.toFun d sites window
          let n := 2*(m+1)
          let W := fun μ => initialEndpoint_fermiKernel
            (fun S => K S μ * initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
          ∀ z : FieldOccurrence,
            (∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
              let S := Finset.univ.image (initialEndpoint_originalTuple l x)
              ∑' μ : FirstBulkSourceMultiIndex,
                if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
                  ENNReal.ofReal (‖W μ n l x‖ * (c.val/4)^n * (ρ : ℝ)^firstBulkSourceDegree μ *
                    Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
                    (Nat.factorial (n-1) : ℝ)) else 0) ≤ ENNReal.ofReal (C*(δ+(ρ : ℝ))) := by
  intro c
  obtain ⟨d,hd,hdCap,hangle,hgeometry,L,T,a,R,B,q,hR,hR₁,hB,hq,hstatic⟩ :=
    staticFirstStepJointSource_uniform_of_externalInputs F.D W c (lt_min hcap (by norm_num : (0 : ℝ) < 1/2))
      hexistence hparity
  have hd₁ : d ≤ 1/2 := hdCap.trans (min_le_right _ _)
  let C := 1+B
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  let s : {x : ℝ // 0 < x} := ⟨d/2, half_pos hd⟩
  let κ : {x : ℝ // 0 < x} := ⟨a.val/8, div_pos a.property (by norm_num)⟩
  let η := a.val/2
  have hsd : s.val ≤ d := by dsimp [s]; linarith
  have hs : s.val ≤ 1 := hsd.trans (hd₁.trans (by norm_num))
  obtain ⟨_,hη,hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs
  have hlim : Tendsto (initialEndpoint_initialBudget s.val η C q) atTop (nhds 0) := by
    have h := initialEndpoint_budget_tendsto_zero s.val η (C*C) q hq
    unfold initialEndpoint_initialBudget
    simpa only [mul_assoc] using h
  refine ⟨d,hd,hdCap,hangle,L,T,a,R,C,q,s,κ,η,hR,hR₁,hC,hq,hs,hsd,hη,hmargin,
    hgeometry,hlim,initialEndpoint_scaleExponent_ge_one,?_⟩
  filter_upwards [hstatic,hF.2.2.1] with β hβstatic hβ
  refine ⟨hβ,fun θ => ?_⟩
  let hθ := coefficientRgSlopeMemSlice F.range θ.property β
  intro Q
  intro i twist htwist
  let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
  let e := Real.exp (-q*Real.rpow β (2/5))
  let δ := C*e
  have heδ : e ≤ δ := le_mul_of_one_le_left (Real.exp_nonneg _) hC
  have hBδ : B*e ≤ δ := mul_le_mul_of_nonneg_right hBC (Real.exp_nonneg _)
  have hdangle := hangle i.val i.property
  have hexternal := (hgeometry i).2
  have hdata := hβstatic hβ θ.val hθ Q i twist htwist
  have hzero : FirstSourcesAt Q L (T i) D firstParametersProfile.toFun d c a 0
      (ENNReal.ofReal δ) twist :=
    firstSourcesAt_mono_bound Q L (T i) D firstParametersProfile.toFun d c a 0 _ _ twist
      (ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_zero, add_zero] using hBδ)) (hdata 0 hR.le).1
  have hscalar (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ R) :
      FirstBulkScalarBoundAt Q L (T i) D firstParametersProfile.toFun d c.val ρ δ C twist := by
    have hcard := firstBulkSourceCardinalityAt_mono_budget Q L (T i) D firstParametersProfile.toFun
      d c.val ρ _ _ _ _ twist ρ.property hBδ hBC (hdata ρ hρ).2.1
    intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L (T i) D firstParametersProfile.toFun d c a
      ρ δ C twist _ (hdata ρ hρ).1 hcard J A Afree hA hfree site hinj window
  have hbudget (ρ : ℝ≥0) : ENNReal.ofReal (B*(e+(ρ : ℝ))) ≤
      ENNReal.ofReal (C*(δ+(ρ : ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul hBC (add_le_add_left heδ _) (by positivity) (zero_le_one.trans hC)
  have hsource (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ R) :
      FirstSourcesAt Q L (T i) D firstParametersProfile.toFun d c a ρ
        (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist ∧
      FirstBulkSourceWindowNormAt Q L (T i) D firstParametersProfile.toFun d c a ρ
        (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist ∧
      FirstBulkScalarBoundAt Q L (T i) D firstParametersProfile.toFun d c.val ρ δ C twist ∧
      FirstBulkFastIdentityAt Q L (T i) D firstParametersProfile.toFun d 1 ρ twist ∧
      FirstBulkWindowConvergenceAt Q L (T i) D firstParametersProfile.toFun d c a ρ twist ∧
      FirstBulkMarkedNormAt Q L (T i) D firstParametersProfile.toFun d c a ρ
        (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist := by
    obtain ⟨hS,_,_,hM⟩ := hdata ρ hρ
    have hS' := firstSourcesAt_mono_bound Q L (T i) D firstParametersProfile.toFun d c a ρ _ _
      twist (hbudget ρ) hS
    exact ⟨hS',firstBulkSourceWindowNormAt_of_firstSourcesAt Q L (T i) D firstParametersProfile.toFun
      d c a ρ _ twist hS',hscalar ρ hρ,
      firstBulkFastIdentityAt_unscaled_of_firstSourcesAt Q L (T i) D firstParametersProfile.toFun
        d c a ρ _ twist hS',
      firstBulkWindowConvergenceAt_of_firstSourcesAt Q L (T i) D firstParametersProfile.toFun
        d c a ρ _ ENNReal.ofReal_ne_top twist hS',
      fun J sites window => (hM J sites window).trans (hbudget ρ)⟩
  have hstep : GeneralFamilyFirstStepAt Q L (T i) D firstParametersProfile c a R δ C
      (initialEndpoint_initialBudget s.val η C q β) ε s κ twist := by
    refine ⟨firstBulkSourceWindowNormAt_of_firstSourcesAt Q L (T i) D firstParametersProfile.toFun
    d c a 0 _ twist hzero,hscalar 0 hR.le,firstBulkZeroSourceTranslationAt Q L (T i) D twist
    firstParametersProfile.toFun d,
    firstBulkMatchingRecoveryAt_of_radius hbulk Q L (T i) D firstParametersProfile
      hd₁ hdangle hexternal,hsource,?_,?_⟩
    · intro sites
      have hraw := ((hzero.1.1 ∅ 0 0 (by intro e; simp) (by intro e he; simp at he)).1 sites).2.1
      have hraw : _ ≤ ENNReal.ofReal (C*δ) := hraw.trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by dsimp [δ]; positivity) hC))
      have hK : anchoredKernelNorm
          (initialEndpoint_bulkSignedKernel Q L (T i) D twist firstParametersProfile.toFun d sites)
          a c ≠ ⊤ := by
        unfold initialEndpoint_bulkSignedKernel
        rw [initialEndpoint_signedEffectiveKernel_anchoredNorm]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw
      let W := initialEndpoint_physicalInteraction Q L (T i) D twist firstParametersProfile.toFun d
        sites a c hK hdangle hexternal
      have hnormAt (e : ConditionalRGDegreeParameter) (he : 4 / e.val ≤ c.val) :
          conditionalRGInfraredEndpointNorm e s κ W.kernel ≤
            ENNReal.ofReal (initialEndpoint_initialBudget s.val η C q β) := by
        change conditionalRGInfraredEndpointNorm e s κ
          (initialEndpoint_fermiKernel
            (initialEndpoint_bulkSignedKernel Q L (T i) D twist firstParametersProfile.toFun d sites)
            (initialEndpoint_fermiPoints D.weights)) ≤ _
        unfold initialEndpoint_bulkSignedKernel
        rw [initialEndpoint_norm_congr _ _ _
          (initialEndpoint_signedEffectiveKernel_norm _ _ L (T i) D firstParametersProfile.toFun d sites) e s κ]
        have hnorm := initialEndpoint_norm_le
          (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
            (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
            L (T i) D firstParametersProfile.toFun d sites) (initialEndpoint_fermiPoints D.weights)
          e s κ η a c hs hη hmargin he
        apply (hnorm.trans (mul_le_mul' le_rfl hraw)).trans_eq
        exact (ENNReal.ofReal_mul (by positivity)).symm
      have hbound := hnormAt ε (div_le_div_of_nonneg_right (by norm_num) ε.property.1.le)
      have hreserve := hnormAt (initialEndpoint_reservedDegreeParameter ε) (by
        change 4 / (ε.val / 4) ≤ 16 / ε.val
        rw [div_div_eq_mul_div]
        norm_num)
      exact ⟨W,rfl,rfl,rfl,rfl,hbound,initialEndpoint_momentBudget W ε s κ _ hs hbound,
        (initialEndpoint_localization W).2,initialEndpoint_scaleGain W ε s κ _ hs hreserve⟩
    · intro ρ hρ
      refine ⟨?_,?_⟩
      · intro J sites window r
        have hmarked := (hsource ρ hρ).2.2.2.2.2 J sites window
        exact (initialEndpoint_sourceMomentNorm_le _ a ⟨a.val/2,half_pos a.property⟩ c ρ r
          (a.val/2) (half_pos a.property) (by dsimp; linarith)).trans
            (mul_le_mul' le_rfl hmarked)
      · intro J A hA v root
        exact initialEndpoint_freeSource_le D.weights twist htwist J A ρ v ρ.property
          (hρ.trans hR₁) hA root

  refine ⟨hstep,?_⟩
  intro ρ hρ
  exact ⟨fun J sites => ((hdata ρ hρ).2.2.1 J sites).trans (hbudget ρ),
    fun m e J sites window => hstep.orderedRepeatedSource ρ hρ m e J sites window⟩

/-- The pilot endpoint and its absolute Taylor majorant hold on one
compact neighborhood of the free weights. The coefficient parameter
stays fixed when the weight varies within this neighborhood. -/
theorem generalFamilyCompactFirstStep_of_externalInputs
    (F : Family) (hF : Admissible F) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ r : ℝ, 0 < r ∧
      (∀ θ : F.K,
        (∀ w : LiquidHoneycombWeights, ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
            (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))‖ ≤ r →
          w ∈ W.weights) ∧
        Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
          (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))) r ⊆
          coefficientRgLogLiquidCoordinates '' W.weights) ∧
    ∃ (d : ℝ) (hd : 0 < d), d ≤ 1/2 ∧
    ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
    ∃ (L : ℕ+) (T : W.weights → Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C q : ℝ) (s κ : {x : ℝ // 0 < x}) (η : ℝ),
      0 < R ∧ R ≤ 1 ∧ 1 ≤ C ∧ 0 < q ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      (∀ i : W.weights,
        6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
        4*d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi) ∧
      Tendsto (initialEndpoint_initialBudget s.val η C q) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ θ : F.K,
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
        β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
      ∀ (i : W.weights) (twist : Fin 3 → ℂ), (∀ k, ‖twist k‖ = 1) →
        let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
        let δ := C*Real.exp (-q*Real.rpow β (2/5))
        GeneralFamilyFirstStepAt Q L (T i) D firstParametersProfile c a R δ C
          (initialEndpoint_initialBudget s.val η C q β) ε s κ twist ∧
        ∀ (ρ : ℝ≥0), (ρ : ℝ) ≤ R →
          FirstBulkAbsoluteTaylorAt Q L (T i) D firstParametersProfile.toFun d c a ρ
            (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist ∧
          ∀ (m : ℕ) (e : FirstSourceEdge) (J : Finset FirstSourceEdge)
            (sites : ℕ ≃ HexCoord) (window : Finset HexVertex),
          let K := firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L (T i) D firstParametersProfile.toFun d sites window
          let n := 2*(m+1)
          let W := fun μ => initialEndpoint_fermiKernel
            (fun S => K S μ * initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
          ∀ z : FieldOccurrence,
            (∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
              let S := Finset.univ.image (initialEndpoint_originalTuple l x)
              ∑' μ : FirstBulkSourceMultiIndex,
                if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
                  ENNReal.ofReal (‖W μ n l x‖ * (c.val/4)^n * (ρ : ℝ)^firstBulkSourceDegree μ *
                    Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
                    (Nat.factorial (n-1) : ℝ)) else 0) ≤ ENNReal.ofReal (C*(δ+(ρ : ℝ))) := by
  intro c
  obtain ⟨W,r,hr,hW⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes F.K hF.1
  obtain ⟨d,hd,hdCap,h⟩ := generalFamilyCompactFirstStep_onWeights_of_externalInputs F hF ε W
    (by norm_num : (0 : ℝ) < 1/2) hexistence hparity hbulk
  exact ⟨W,r,hr,hW,d,hd,hdCap.trans (min_le_right _ _),h⟩

end TiltedIsing.Impl.RG.Weak51

