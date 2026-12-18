-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceDifferenceMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceTraceDifferenceMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceScaleBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceScaleBudget
import Mathlib.Tactic

/-! # The actual cutoff trace inputs from the irrelevant difference norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem normalizedTraceDifference_le
    (γ ζ τ A e : ℝ≥0∞) (c : ℝ) (hc : 0 < c)
    (m : ℕ → ℕ → ℕ → ℝ≥0∞) (w : ℕ → ℝ≥0∞) (q f : ℕ)
    (hi : referenceUV_uvIrrelevantPair q f) (hm : ∀ r, m r q f = A*w r)
    (hnorm : (τ*ζ^q*A)*e = ENNReal.ofReal c) :
    (∑' r, γ^r*w r) ≤ (e*ENNReal.ofReal c⁻¹) * (τ*referenceUV_uvIrrelevantJointMass γ ζ m) := by
  let b := τ*ζ^q*A
  let d := e*ENNReal.ofReal c⁻¹
  have he : b*d = 1 := by
    unfold d
    rw [← mul_assoc, show b*e = ENNReal.ofReal c from hnorm,
      ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have H := referenceUV_uvIrrelevantJointMass_scaledDegreeSeries_le γ ζ τ A m
    (fun r _ _ => w r) q f hi hm
  calc
    _ = d*(b*(∑' r, γ^r*w r)) := by rw [← mul_assoc, mul_comm d b, he, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl H

/-- The actual cutoff difference of the two-source trace input
has the same dimensional gain as its undifferenced counterpart. -/
theorem referenceUV_torusTwoSourceFermionDifferenceSeries_le_of_irrelevantMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ : ℝ≥0∞)
    (f : ℕ) (hf : 2 ≤ f) (hef : Even f) :
    let I := referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ
        (referenceUV_fermionFugacity ε h))
    (∑' r, γ^r*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ
      (⟨0,by omega⟩ : Fin f)) ≤
      (ENNReal.ofReal ((2 : ℝ)^(-h*(f/2 : ℕ)))*ENNReal.ofReal ((ρ^2/ε^f)⁻¹))*I := by
  intro I
  let τ := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let A := ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ f)
  let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ
    (referenceUV_fermionFugacity ε h)
  let w (r : ℕ) := referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ
    (⟨0,by omega⟩ : Fin f)
  refine normalizedTraceDifference_le γ ζ τ A _ (ρ^2/ε^f) (by positivity) m w 2 f
    (by unfold referenceUV_uvIrrelevantPair; simp) ?_
    (referenceUV_twoSource_scale_ratio ε ρ hε hρ h f hef)
  intro r
  unfold m referenceUV_torusSteinerInputDifferenceMass
  rw [dite_eq_left ⟨hf,hef⟩]
  have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f+2)) : Fin f ⊕ Fin 2) =
      .inl ⟨0,by omega⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    rfl
  rw [hj]
  rfl

/-- The marked trace cutoff difference is controlled by the actual
irrelevant difference, paying the three-source scale factor. -/
theorem referenceUV_torusOneSourceTraceDifferenceSeries_le_of_irrelevantMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (γ : ℝ≥0∞) :
    let τ := referenceUV_uvNormScale h
    let I := τ * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ
        (referenceUV_fermionFugacity ε h))
    (∑' r, γ^r*referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ) ≤
      (1024*ENNReal.ofReal C*ENNReal.ofReal ((ρ^3/ε^2)⁻¹))*(τ*I) := by
  intro τ I
  let ζ := referenceUV_sourceFugacity ρ h
  let A := ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ 2)
  let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ
    (referenceUV_fermionFugacity ε h)
  let w (r : ℕ) := referenceUV_torusThreeSourceQuadraticDifferenceOrderMass r L hL M h n p v κ
  have hm (r : ℕ) : m r 3 2 = A*w r := by
    unfold m referenceUV_torusSteinerInputDifferenceMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    rfl
  have H := normalizedTraceDifference_le γ ζ τ A τ (ρ^3/ε^2) (by positivity) m w 3 2
    (by decide) hm (referenceUV_threeSourceQuadratic_scale_ratio ε ρ hε hρ h)
  calc
    _ ≤ ∑' r, (1024*ENNReal.ofReal C)*(γ^r*w r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact (mul_le_mul' le_rfl (referenceUV_torusOneSourceTraceDifferenceOrderMass_le
        r L hL M h n p v hv C hC hbound κ hκ)).trans_eq (by unfold w; ac_rfl)
    _ ≤ (1024*ENNReal.ofReal C)*((τ*ENNReal.ofReal ((ρ^3/ε^2)⁻¹))*I) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl H
    _ = _ := by ac_rfl

end TiltedIsing.Impl.RG
