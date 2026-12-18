-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedChart
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformMargin
import Mathlib.Tactic

/-! # Actual HMSOS moving classes with one fixed dispersion witness -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- The signed moving class and the outer infrared chart can be chosen
with a prescribed physical dispersion witness. Thus the matrix and bare
dispersion bounds of that witness may be used before choosing the degree
weight and shrinking the outer cutoff (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosEqualWeightMovingOuterChart_of_witness_and_cutoffCeiling
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    {c S : ℝ} (hc : 1 ≤ c) (hS : 0 < S) :
    ∃ (A : HmsosEqualWeightMovingSourceClass c)
      (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData),
      ∃ r : {u : ℝ // 0 < u}, A.witness = W ∧ A.b = A.s.val ∧ A.s.val ≤ S ∧
      ∀ y, let P := sourceFastSetup A.fastFamily y
        (D y).shell.dStar = A.s ∧
        movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (D y).shell.chi q = P.chi q) ∧
        ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω') := by
  let w := honeycombUnitWeights
  let B := kasteleynDressedDispersionSourceWith w W
  let A₀ := firstStepFamilyMovingSupportConstant B
  have hA₀ : 0 < A₀ := firstStepFamilyMovingSupportConstant_pos B
  have hb := firstIntegrationBoundaryScale_pos w
  have hr := firstStepFamily_liquidRoot_distance_pos w
  let E := firstStepFamilyExternalControl w firstParametersProfile.gevrey
    firstParametersProfile.support firstParametersProfile.plateau
  let C₀ := (2 * Real.exp 1 * c) * (3 * Real.exp E.exponent * E.mass)
  have hC₀ : 0 ≤ C₀ := by positivity [E.mass_pos, zero_le_one.trans hc]
  have hg := liquidTriangleGap_pos w
  have hp : 0 < freeDimerPressure w :=
    (freeDimerPressureLowerBound_pos hg).trans_le (freeDimerPressure_ge_lowerBound w hg le_rfl)
  let m := min (1 / 4) (min (firstIntegrationBoundaryScale w / 4)
    (min (‖liquidRootPlus w - liquidRootMinus w‖ / 12) (firstStepFamilyMarginScale (freeDimerPressure w) C₀)))
  have hm : 0 < m := lt_min (by norm_num) (lt_min (by positivity) (lt_min
    (by positivity) (firstStepFamilyMarginScale_pos hp)))
  let t := min (dressedSourceFastScale B) (m / A₀)
  have ht : 0 < t := lt_min (dressedSourceFastScale_spec B).1 (div_pos hm hA₀)
  have hAt : A₀ * t ≤ m := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (dressedSourceFastScale B) (m / A₀)) hA₀.le
    rwa [mul_div_cancel₀ _ hA₀.ne'] at h
  let q := min (dressedDispersionFamilyExactZeroScale B) (coefficientRgMovingOuterScaleLimit B)
  have hq : 0 < q := lt_min (dressedDispersionFamilyExactZeroScale_pos B)
    (coefficientRgMovingOuterScaleLimit_pos B)
  let s : {x : ℝ // 0 < x} := ⟨min t (min q (min 1 S)), lt_min ht (lt_min hq (lt_min one_pos hS))⟩
  have hst : s.val ≤ t := min_le_left _ _
  have hsq : s.val ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁ : s.val ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsS : s.val ≤ S := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hs, hs', C, K, hscale, hw, hkernel, hprofile, hmass, hexponent, hCb, _⟩ :=
    kasteleynMovingFastFamilyOf_fullClass_control w W E t (min_le_left _ _)
      (hAt.trans (min_le_left _ _))
      (hAt.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hAt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      s hst s.val s.property hst
  have hsm : C.scale ≤ firstStepFamilyMarginScale (freeDimerPressure w) C₀ := by
    rw [hscale]
    exact ((mul_le_mul_of_nonneg_left hst hA₀.le).trans hAt).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc' : 0 ≤ 2 * Real.exp 1 * c := by positivity [zero_le_one.trans hc]
  have hcost : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) ≤ C₀ :=
    firstStepFamilyExternalCostConstant_le C hc' hexponent hmass.le
  let A : HmsosEqualWeightMovingSourceClass c :=
    ⟨s, hs₁, s.val, s.property, W, hs, hs', C, K, hw, hscale, hkernel, hprofile,
      (firstStepFamilyMarginScale_spec hp C.scale_pos.le hsm hcost).2, hCb⟩
  let F : DressedDispersionSourceExactZeroFamily :=
    { source := B
      s₀ := s
      bStar := s.val
      bStar_pos := s.property
      s₀_small := hsq.trans (min_le_left _ _)
      bStar_small := hsq.trans (min_le_left _ _) }
  obtain ⟨D, hD⟩ := coefficientRgMovingOuterCutoffs_of_scale F (hsq.trans (min_le_right _ _))
  obtain ⟨r, hr⟩ := movingFirstStepFermiPoints_separated A.fastFamily
  refine ⟨A, D, r, rfl, rfl, hsS, fun y => ?_⟩
  obtain ⟨hs, hp, hsym, hlin, hA, hχ⟩ := hD y
  have hp' : movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p := hp
  refine ⟨hs, hp', hsym, hlin, hA, hχ, ?_⟩
  intro ω ω' hne
  rw [← hp']
  exact hr y ω ω' hne

end TiltedIsing.Impl.RG
