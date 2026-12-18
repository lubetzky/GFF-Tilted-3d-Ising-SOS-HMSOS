-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
public import TiltedIsing.Impl.RG.FirstParametersProfile
import Mathlib.Tactic

/-! # Full class for the original-model moving family

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The scale threshold is chosen before the moving parameter.
The covariance, external multiplier, original symbol, and common envelope
are the actual source objects. No symbol or external-norm premise is added.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- The moving support radius constant is positive. -/
theorem firstStepFamilyMovingSupportConstant_pos (S : DressedSourceWitnessedData) :
    0 < firstStepFamilyMovingSupportConstant S :=
  add_pos (dressedSourceChartControl S).matrixBound_pos
    (dressedSourcePointEstimate S).pointBound_pos

/-- The two original bare roots have positive separation. -/
theorem firstStepFamily_liquidRoot_distance_pos (w : LiquidHoneycombWeights) :
    0 < ‖liquidRootPlus w-liquidRootMinus w‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hfst := congrArg Prod.fst (sub_eq_zero.mp h)
  simp only [liquidRootPlus, liquidRootMinus] at hfst
  linarith [(liquidRootAngles_mem_Ioo w).1.1]

/-- At every sufficiently small fixed scale there is one full class serving
the whole moving parameter ball. The external gain scale is a fixed source
constant times `s₀`, so its interior convolution bound is `O(s₀)`. -/
theorem kasteleynMovingFastFamily_fullClass (w : LiquidHoneycombWeights) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        C.externalMass = (firstStepFamilyExternalControl w firstParametersProfile.gevrey
          firstParametersProfile.support firstParametersProfile.plateau).mass ∧
        C.externalExponent ≤ (firstStepFamilyExternalControl w firstParametersProfile.gevrey
          firstParametersProfile.support firstParametersProfile.plateau).exponent := by
  let S := kasteleynDressedDispersionSource w
  let A := firstStepFamilyMovingSupportConstant S
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos S
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hdist := firstStepFamily_liquidRoot_distance_pos w
  let ε := min (dressedSourceFastScale S)
    (min ((1/4)/A) (min ((firstIntegrationBoundaryScale w/4)/A)
      ((‖liquidRootPlus w-liquidRootMinus w‖/12)/A)))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (dressedSourceFastScale_spec S).1
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε,hε,?_⟩
  intro s hsε b hb hbε
  have hs : s.1 ≤ dressedSourceFastScale S := hsε.trans (min_le_left _ _)
  have hbsmall : b ≤ dressedSourceFastScale S := hbε.trans (min_le_left _ _)
  let F := kasteleynMovingFastFamily w s b hb hs hbsmall
  let d := A*s.1
  have hd : 0 < d := mul_pos hA s.property
  have hdquarter : d ≤ 1/4 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa [d, mul_comm] using hh
  have hdboundary : d ≤ firstIntegrationBoundaryScale w/4 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    simpa [d, mul_comm] using hh
  have hddist : d ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa [d, mul_comm] using hh
  have hbare : (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol w := by
    funext k
    exact kasteleynBareDispersion_plane w k
  have hsupport (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (k : ℝ × ℝ) (hk : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0) :
      ∃ t : ℝ × ℝ, ∃ m n : ℤ,
        k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
        (‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d) := by
    obtain ⟨t,m,n,ht,hball⟩ := firstStepFamilyMoving_support_lift F y k hk
    refine ⟨t,m,n,ht,?_⟩
    have hball' : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d := by
      simpa [F, kasteleynMovingFastFamily, kasteleynMovingFastFamilyOf, kasteleynDressedDispersionSource,
        kasteleynDressedDispersionSourceData, DressedDispersionSourceData.withDefaultWitness,
        kasteleynDressedDispersionSourceWith,
        kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
        Complex.equivRealProd, d, A, S] using hball
    exact hball'.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
  obtain ⟨C,K,hscale,hw,hkernel,hext,hmass,hexponent⟩ := firstStepFamilyMovingData_of_symbol_and_support F w hbare
    firstParametersProfile.gevrey firstParametersProfile.support firstParametersProfile.plateau
    d hd (by linarith) (by linarith) (by linarith) hsupport
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,?_,hmass,hexponent⟩
  intro y k
  rw [hscale]
  exact hext y k

/-- **Arbitrary-witness version** : for any admissible witness `W` of the Kasteleyn
source data, at every sufficiently small fixed scale there is one full class serving
the whole moving parameter ball, built on `kasteleynMovingFastFamilyOf w W`. The external gain scale is a fixed source
constant times `s₀`, so its interior convolution bound is `O(s₀)`. -/
theorem kasteleynMovingFastFamilyOf_fullClass (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        C.externalMass = (firstStepFamilyExternalControl w firstParametersProfile.gevrey
          firstParametersProfile.support firstParametersProfile.plateau).mass ∧
        C.externalExponent ≤ (firstStepFamilyExternalControl w firstParametersProfile.gevrey
          firstParametersProfile.support firstParametersProfile.plateau).exponent := by
  let S := kasteleynDressedDispersionSourceWith w W
  let A := firstStepFamilyMovingSupportConstant S
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos S
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hdist := firstStepFamily_liquidRoot_distance_pos w
  let ε := min (dressedSourceFastScale S)
    (min ((1/4)/A) (min ((firstIntegrationBoundaryScale w/4)/A)
      ((‖liquidRootPlus w-liquidRootMinus w‖/12)/A)))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (dressedSourceFastScale_spec S).1
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε,hε,?_⟩
  intro s hsε b hb hbε
  have hs : s.1 ≤ dressedSourceFastScale S := hsε.trans (min_le_left _ _)
  have hbsmall : b ≤ dressedSourceFastScale S := hbε.trans (min_le_left _ _)
  let F := kasteleynMovingFastFamilyOf w W s b hb hs hbsmall
  let d := A*s.1
  have hd : 0 < d := mul_pos hA s.property
  have hdquarter : d ≤ 1/4 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa [d, mul_comm] using hh
  have hdboundary : d ≤ firstIntegrationBoundaryScale w/4 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    simpa [d, mul_comm] using hh
  have hddist : d ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := by
    have hh := (le_div_iff₀ hA).mp (hsε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa [d, mul_comm] using hh
  have hbare : (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol w := by
    funext k
    exact kasteleynBareDispersion_plane w k
  have hsupport (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (k : ℝ × ℝ) (hk : physicalDispersionCutoff (sourceFastSetup F y) k ≠ 0) :
      ∃ t : ℝ × ℝ, ∃ m n : ℤ,
        k = t+(2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) ∧
        (‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d) := by
    obtain ⟨t,m,n,ht,hball⟩ := firstStepFamilyMoving_support_lift F y k hk
    refine ⟨t,m,n,ht,?_⟩
    have hball' : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d := by
      simpa [F, kasteleynMovingFastFamily, kasteleynMovingFastFamilyOf, kasteleynDressedDispersionSource,
        kasteleynDressedDispersionSourceData, DressedDispersionSourceData.withDefaultWitness,
        kasteleynDressedDispersionSourceWith,
        kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
        Complex.equivRealProd, d, A, S] using hball
    exact hball'.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
  obtain ⟨C,K,hscale,hw,hkernel,hext,hmass,hexponent⟩ := firstStepFamilyMovingData_of_symbol_and_support F w hbare
    firstParametersProfile.gevrey firstParametersProfile.support firstParametersProfile.plateau
    d hd (by linarith) (by linarith) (by linarith) hsupport
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,?_,hmass,hexponent⟩
  intro y k
  rw [hscale]
  exact hext y k

end TiltedIsing.Impl.RG
