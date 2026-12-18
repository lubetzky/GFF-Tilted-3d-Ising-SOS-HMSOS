-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceImprovedSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusDegreeSeries
import Mathlib.Tactic

/-! # The scale gain of the actual no-source trace inputs -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The two-source trace degree factor in the scale norm. -/
theorem referenceUV_twoSource_scale_ratio
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (h : ℤ) (f : ℕ) (hf : Even f) :
    (referenceUV_uvNormScale h * referenceUV_sourceFugacity ρ h ^ 2 *
      ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ f)) *
        ENNReal.ofReal ((2 : ℝ)^(-h*(f/2 : ℕ))) = ENNReal.ofReal (ρ^2/ε^f) := by
  obtain ⟨k, hk⟩ := hf
  subst f
  let a : ℝ := (2 : ℝ)^h
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : (2 : ℝ)^(-2*h) = a⁻¹^2 := by
    rw [show -2*h = -(h*2) by ring, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]
  have hf : referenceUV_fermionFugacity ε h ^ (k+k) = a^k/ε^(k+k) := by
    unfold referenceUV_fermionFugacity
    rw [div_pow, ← two_mul k, pow_mul, Real.sq_sqrt ha.le]
  have hl : (2 : ℝ)^(-h*((k+k)/2 : ℕ)) = (a^k)⁻¹ := by
    rw [show (k+k)/2 = k by omega, show -h*(k:ℤ) = -(h*(k:ℤ)) by ring,
      zpow_neg, zpow_mul, zpow_natCast]
  unfold referenceUV_sourceFugacity referenceUV_uvNormScale
  rw [hf, hscale, hl, ← ENNReal.ofReal_pow (mul_nonneg hρ.le ha.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The two-source trace input has its predicted dimensional gain
after extracting its degree from the actual irrelevant norm. -/
theorem referenceUV_torusTwoSourceFermionSeries_le_of_irrelevantMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ T : ℝ≥0∞)
    (f : ℕ) (hf : 2 ≤ f) (hef : Even f)
    (hT : referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (referenceUV_torusSteinerInputMass L hL v M h n κ
        (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal (ρ^2/ε^f)*T) :
    (∑' r, γ^r * referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ
      (⟨0,by omega⟩ : Fin f)) ≤ ENNReal.ofReal ((2 : ℝ)^(-h*(f/2 : ℕ))) * T := by
  let s := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let A := ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ f)
  let U := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
  let W (r _q _f : ℕ) := referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ
    (⟨0,by omega⟩ : Fin f)
  let b := s*ζ^2*A
  let e := ENNReal.ofReal ((2 : ℝ)^(-h*(f/2 : ℕ)))
  have hb : b ≠ 0 := by
    unfold b s ζ A referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    positivity
  have hbt : b ≠ ⊤ := by
    unfold b s ζ A referenceUV_uvNormScale referenceUV_sourceFugacity
    finiteness
  have hm (r : ℕ) : U r 2 f = A*W r 2 f := by
    classical
    unfold U referenceUV_torusSteinerInputMass
    rw [dif_pos ⟨hf,hef⟩]
    have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f+2)) : Fin f ⊕ Fin 2) =
        .inl ⟨0,by omega⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      rfl
    rw [hj]
    rfl
  have hi : referenceUV_uvIrrelevantPair 2 f := by
    unfold referenceUV_uvIrrelevantPair
    simp
  have H := (referenceUV_uvIrrelevantJointMass_scaledDegreeSeries_le γ ζ s A U W 2 f hi hm).trans hT
  have hEq : ENNReal.ofReal (ρ^2/ε^f)*T = b*(e*T) := by
    rw [← referenceUV_twoSource_scale_ratio ε ρ hε hρ h f hef, mul_assoc]
  have hc (x : ℝ≥0∞) : b⁻¹ * (b*x) = x := by rw [← mul_assoc, ENNReal.inv_mul_cancel hb hbt, one_mul]
  exact (hc _).ge.trans ((mul_le_mul' (show b⁻¹ ≤ b⁻¹ from le_rfl)
    (H.trans_eq hEq)).trans_eq (hc _))

end TiltedIsing.Impl.RG
