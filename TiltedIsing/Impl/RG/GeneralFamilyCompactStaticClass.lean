-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactStaticFast
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
import TiltedIsing.Impl.RG.FirstStepFamilyScale
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior
import Mathlib.Tactic

/-! # A static first-step class with common numerical reserves

Theorem 5.13 [`thm:bulk-first-step`]. The class uses the actual fixed-cutoff covariance at
every weight. A common cap is chosen using the pressure floor and the
uniform exterior estimate before evaluating any fast row.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open MeasureTheory Filter
open scoped BigOperators

private theorem staticFastEnvelope_summable {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    let g (x : ℤ × ℤ) := A * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2)))
    let row (x : ℤ × ℤ) := ∑ r : Fin 3, g (fatPatternSymbolNeighbor x r)
    Summable (fun x => firstIntegrationTreeSpatialWeight (b/2) x * row x) := by
  intro g row
  let f : ℤ × ℤ → ℂ := fun x => (g x : ℂ)
  have hg (x : ℤ × ℤ) : 0 ≤ g x := mul_nonneg hA.le (Real.exp_nonneg _)
  have hf (x : ℤ × ℤ) : ‖f x‖ = g x := by
    simp [f, Real.norm_of_nonneg (hg x)]
  obtain ⟨_,_,hdecay⟩ := firstIntegrationExternalWeightedL1_le_of_decay b hb
  have h := (hdecay 1 A (b/2) 0 (by norm_num) (by norm_num) hA.le
    (by simp) f (by intro x; rw [hf]; simp [g])).1
  have hshift (r : Fin 3) : Summable (fun x => firstIntegrationSpatialWeight (b/2) x *
      g (fatPatternSymbolNeighbor x r)) := by
    have hs := firstIntegration_weightedSummable_shift (half_pos hb).le h
      (![ (0,0),(1,0),(0,1)] r)
    simp_rw [hf] at hs
    fin_cases r <;> simpa [fatPatternSymbolNeighbor, show (0,0) = (0 : ℤ × ℤ) from rfl] using hs
  have hsum : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * row x) := by
    simpa only [row, Fin.sum_univ_three, mul_add] using
      ((hshift 0).add (hshift 1)).add (hshift 2)
  apply (hsum.mul_left (Real.exp (b/2))).of_nonneg_of_le
  · intro x
    exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun i _ => hg _))
  · intro x
    exact (mul_le_mul_of_nonneg_right (firstIntegrationTreeSpatialWeight_le _ (half_pos hb).le x)
      (Finset.sum_nonneg (fun i _ => hg _))).trans_eq (mul_assoc _ _ _)

private theorem staticFastMultiplier_mass_le (D : FirstIntegrationCutoff) {J : ℝ}
    (hJ : ∀ k ∈ momentumSquare, ‖firstIntegrationFastMultiplier D k‖ ≤ J) :
    (∫ k, ‖firstIntegrationFastMultiplier D k‖ ∂fatPatternMomentumMeasure) ≤ J := by
  have h := integral_mono_ae (correctGramFastMultiplier_integrable D).norm
    (integrable_const J) (f := fun k => ‖firstIntegrationFastMultiplier D k‖)
    (g := fun _ => J) (by
      filter_upwards [firstStepFamily_ae_momentumSquare] with k hk
      exact hJ k hk)
  simpa using h

/-- Common numerical inputs for the actual fixed-covariance class.
The degree weight and the radius cap both precede the selected scale.
Every member retains the pilot's outer profile and its actual fast
and exterior Fourier kernels. -/
theorem staticFirstStepClass_uniform
    (W : CoefficientRgCompactLiquidWeightSet) {c cap : ℝ} (hc : 0 ≤ c) (hcap : 0 < cap) :
    ∃ (d : ℝ) (hd : 0 < d), d ≤ cap ∧
    ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
    ∃ (C : FirstStepFamilyConstants) (K : W.weights → FirstStepFamilyData Unit C) (P₀ E a₀ : ℝ),
      C.scale = d ∧
      CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
        (fun i => freeDimerPressure (K i).weights) c P₀ d C.ordinaryMass E
        a₀ C.externalMass C.rowMass ∧
      ∀ i : W.weights,
        let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
        (K i).weights = i.val ∧ 6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
        4*d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi ∧
        (∀ x, (K i).covariance.kernel () x = firstIntegrationFastKernel D x) ∧
        (∀ x, (K i).externalKernel () x =
          firstIntegrationExternalKernel i.val firstParametersProfile.toFun (2*d) 0 x) ∧
        (∀ x, (K i).covariance.interior () x =
          correctFastCovarianceKernel D x 0) ∧
        ∀ x, firstIntegrationFastMajorant D x ≤ (K i).envelope x := by
  obtain ⟨d₀,hd₀,hfast⟩ := staticFirstStepFastKernel_uniformDecay W
  obtain ⟨P₀,hP₀,hpress⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨M,e,hM,he,hext⟩ := Transfer.witnessFirstStep_planarExterior_uniform
    firstParametersProfile.gevrey firstParametersProfile.support
  let E := (2 * Real.exp 1 * c) * (3 * Real.exp e * (2*M))
  let d := min cap (min d₀ (firstStepFamilyMarginScale P₀ E))
  have hd : 0 < d := lt_min hcap (lt_min hd₀ (firstStepFamilyMarginScale_pos hP₀))
  have hdmargin := (min_le_right cap _).trans (min_le_right d₀ (firstStepFamilyMarginScale P₀ E))
  obtain ⟨_,hmargin⟩ := firstStepFamilyMarginScale_spec hP₀ hd.le hdmargin (le_refl E)
  obtain ⟨hangle,A,b,hA,hb,hdhalf,hdecay⟩ := hfast d hd
    ((min_le_right cap _).trans (min_le_left d₀ (firstStepFamilyMarginScale P₀ E)))
  obtain ⟨J,B,hJ,_,hjets⟩ := staticFirstStepFastMultiplier_uniformJets W d hd
  let ae := e * Real.sqrt (2*d) / 2
  have hae : 0 < ae := by dsimp [ae]; positivity
  have haee : ae ≤ e := by
    have h := (Real.sqrt_le_iff).2 ⟨zero_le_one, show 2*d ≤ 1^2 by linarith⟩
    dsimp [ae]
    nlinarith [mul_le_mul_of_nonneg_left h he.le]
  let row (x : ℤ × ℤ) := ∑ r : Fin 3,
    A * Real.exp (-b * Real.sqrt (momentumNorm
      ((fatPatternSymbolNeighbor x r).1,(fatPatternSymbolNeighbor x r).2)))
  have hrow (x : ℤ × ℤ) : 0 ≤ row x :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg hA.le (Real.exp_nonneg _))
  have hsum := staticFastEnvelope_summable hA hb
  dsimp only at hsum
  let G := 1 + ∑' x, firstIntegrationTreeSpatialWeight (b/2) x * row x
  have hG : 0 < G := by
    dsimp only [G]
    have hmass : 0 ≤ ∑' x, firstIntegrationTreeSpatialWeight (b/2) x * row x :=
      tsum_nonneg (fun x => mul_nonneg (Real.exp_nonneg _) (hrow x))
    linarith
  let C : FirstStepFamilyConstants :=
    { ordinaryMass := J
      ordinaryMass_pos := hJ
      scale := d
      scale_pos := hd
      scale_le_half := hdhalf
      externalExponent := ae
      externalExponent_pos := hae
      externalMass := 2*M
      externalMass_pos := by positivity
      rowExponent := b/2
      rowExponent_pos := half_pos hb
      rowMass := G
      rowMass_pos := hG }
  let cut (i : W.weights) := firstParametersCutoff i.val d hd (hangle i.val i.property)
  have hdata (i : W.weights) :
      ∃ K : FirstStepFamilyData Unit C, K.weights = i.val ∧
        (∀ x, K.covariance.kernel () x = firstIntegrationFastKernel (cut i) x) ∧
        (∀ x, K.externalKernel () x =
          firstIntegrationExternalKernel i.val firstParametersProfile.toFun (2*d) 0 x) ∧
        (∀ x, K.covariance.interior () x =
          correctFastCovarianceKernel (cut i) x 0) ∧
        ∀ x, firstIntegrationFastMajorant (cut i) x ≤ K.envelope x := by
    let w := i.val
    let D := cut i
    obtain ⟨houter,hsep,hD⟩ := hdecay w i.property
    have hboundary : d < firstIntegrationBoundaryScale w / 2 := by
      obtain ⟨hp,hm⟩ := firstIntegration_liquidRoot_norm w
      rw [hp,hm,max_self] at houter
      unfold firstIntegrationBoundaryScale
      linarith
    obtain ⟨_,_,_,_,hprofile⟩ := firstExternalNode w firstParametersProfile.gevrey
      firstParametersProfile.support firstParametersProfile.plateau
    obtain ⟨hplateau,hneighbor,hfourier,_⟩ := hprofile d hd hdhalf
    obtain ⟨hs₀,hm₀⟩ := hext w (2*d) (by positivity) (by linarith) 0 ae le_rfl
    obtain ⟨hs₁,hm₁⟩ := hext w (2*d) (by positivity) (by linarith) 1 ae le_rfl
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hm₀ hm₁
    let cov : FirstStepFamilyCovariance Unit C.toFirstStepFamilyGramConstants :=
      { symbol := kasteleynSymbol w
        multiplier := fun _ => firstIntegrationFastMultiplier D
        cutoff := fun _ k => (D.chi k : ℂ)
        multiplier_integrable := fun _ => correctGramFastMultiplier_integrable D
        multiplier_mass := fun _ => staticFastMultiplier_mass_le D (by
          intro k hk
          simpa [D,cut,shellMultiPartial,shellPartialXIterate,shellPartialYIterate]
            using hjets w i.property (hangle w i.property) k hk 0 0)
        identity := fun _ => (firstStepFamilyFixed w).identity ⟨D,rfl⟩
        interior_measurable := fun _ => (firstStepFamilyFixed w).interior_measurable ⟨D,rfl⟩
        interior_bound := fun _ => (firstStepFamilyFixed w).interior_bound ⟨D,rfl⟩ }
    have hmajor (x : ℤ × ℤ) : firstIntegrationFastMajorant D x ≤ row x :=
      Finset.sum_le_sum (fun r _ => hD (fatPatternSymbolNeighbor x r))
    refine ⟨{
               weights := w
               covariance := cov
               symbol_eq := rfl
               externalMultiplier := fun _ => firstIntegrationExternalCutoffSymbol w
                 firstParametersProfile.toFun (2*d)
               external_plateau := ?_
               externalKernel := fun _ => firstIntegrationExternalKernel w firstParametersProfile.toFun (2*d) 0
               external_fourier := ?_
               externalInterior := fun _ => firstIntegrationExternalKernel w firstParametersProfile.toFun (2*d) 1
               external_interior_fourier := ?_
               external_neighbor := fun _ => hneighbor
               external_summable := fun _ => hs₀
               external_mass := fun _ => hm₀.trans (by dsimp [C]; linarith)
               external_interior_summable := fun _ => hs₁
               external_interior_mass := fun _ => hm₁.trans_eq (by dsimp [C]; ring)
               envelope := row
               envelope_nonneg := hrow
               envelope_summable := hsum
               envelope_mass := by dsimp [C,G]; linarith
               ordinary_le := fun _ x => (firstIntegrationFastMajorant_ordinary_le D x).trans (hmajor x)
               restricted_le := fun _ I z hz x =>
                 (firstIntegrationFastMajorant_dominates D I z hz x).trans (hmajor x) },
        rfl,fun _ => rfl,fun _ => rfl,fun x => by
          simp only [FirstStepFamilyCovariance.interior, cov, correctFastCovarianceKernel, sub_zero]
          rfl,hmajor⟩
    · intro _ k hk
      have h := hplateau D rfl rfl hsep k
      exact mul_right_cancel₀ hk (h.trans (one_mul _).symm)
    · intro _ x
      simpa only [Fin.val_zero, pow_zero, one_mul] using hfourier hboundary 0 x
    · intro _ x
      simpa only [Fin.val_one, pow_one] using hfourier hboundary 1 x
  choose K hw hcov hextK hInt hmaj using hdata
  let a₀ := min (b/2) ae
  refine ⟨d,hd,min_le_left _ _,hangle,C,K,P₀,E,a₀,rfl,?_,?_⟩
  · exact ⟨⟨by positivity,hP₀,hd,hmargin,fun i => by rw [hw i]; exact hpress _ i.property,
        fun _ => rfl,fun _ => le_rfl,fun _ =>
          firstStepFamilyExternalCostConstant_le C (by positivity) haee le_rfl⟩,
      hc,lt_min (half_pos hb) hae,fun _ => min_le_left _ _,fun _ => min_le_right _ _,
      fun _ => le_rfl,fun _ => le_rfl⟩
  · intro i
    obtain ⟨ho,hs,_⟩ := hdecay i.val i.property
    exact ⟨hw i,hs,ho,hcov i,hextK i,hInt i,hmaj i⟩

end TiltedIsing.Impl.RG.Weak51

