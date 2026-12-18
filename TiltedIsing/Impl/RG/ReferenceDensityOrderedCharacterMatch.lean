-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityOrderedQuotient
public import TiltedIsing.Impl.RG.ReferenceDensityFullCellPairing
public import TiltedIsing.Impl.RG.ReferenceDensityCharacterAnchor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # Restored Fourier tests on the ordered source coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Product of source characters, on the lifted readout coordinates. -/
@[expose] noncomputable def referenceDensityLiftedSourceCharacter
    {m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ)
    (x : (Fin 0 ⊕ Fin m) → ℝ × ℝ) : ℂ :=
  ∏ j, referenceDensityTorusCharacter L (-p j) (referenceUV_toSquareTorus L (x (Sum.inr j)))

private theorem character_norm (L : ℝ) (p : ℤ × ℤ) (z : ReferenceUVSquareTorus L) :
    ‖referenceDensityTorusCharacter L p z‖ = 1 := by
  simp only [referenceDensityTorusCharacter, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- The product of lifted source characters has unit modulus. -/
theorem referenceDensityLiftedSourceCharacter_norm
    {m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ) (x : (Fin 0 ⊕ Fin m) → ℝ × ℝ) :
    ‖referenceDensityLiftedSourceCharacter L p x‖ = 1 := by
  simp only [referenceDensityLiftedSourceCharacter, norm_prod, character_norm, Finset.prod_const_one]

/-- The real coordinate of the lifted Fourier test is measurable. -/
theorem referenceDensityLiftedSourceCharacter_re_measurable
    {m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ) :
    Measurable (fun x => (referenceDensityLiftedSourceCharacter L p x).re) := by
  apply Complex.continuous_re.measurable.comp
  apply Finset.measurable_prod
  intro j _
  exact ((referenceDensityTorusCharacter_continuous L _).measurable.comp
    (referenceUV_toSquareTorus_measurable L)).comp (measurable_pi_apply _)

/-- The imaginary coordinate of the lifted Fourier test is measurable. -/
theorem referenceDensityLiftedSourceCharacter_im_measurable
    {m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ) :
    Measurable (fun x => (referenceDensityLiftedSourceCharacter L p x).im) := by
  apply Complex.continuous_im.measurable.comp
  apply Finset.measurable_prod
  intro j _
  exact ((referenceDensityTorusCharacter_continuous L _).measurable.comp
    (referenceUV_toSquareTorus_measurable L)).comp (measurable_pi_apply _)

private theorem ae_pinned_anchor_zero
    {G : Type*} [MeasurableSpace G] [Zero G] [MeasurableSingletonClass G]
    (μ : Measure G) [SigmaFinite μ] {n : ℕ} (a : Fin n) :
    ∀ᵐ x ∂referenceUV_pinnedHaar μ a, x a = 0 := by
  let ν (i : Fin n) := if i = a then Measure.dirac (0 : G) else μ
  have (i : Fin n) : SigmaFinite (ν i) := by
    by_cases hi : i = a <;> simp [ν, hi] <;> infer_instance
  change ∀ᵐ x ∂Measure.pi ν, x a = 0
  exact (Measure.tendsto_eval_ae_ae (μ := ν) (i := a)).eventually
    (show ∀ᵐ z ∂ν a, z = 0 by simp [ν, ae_dirac_eq])

/-- Restoring the anchor and converting back from ordinary source
coefficients identifies the ordered pairing with the polarized
Fourier coefficient. The real and imaginary pairings use the two
bounded real components of one character test. -/
theorem referenceDensityOrderedCharacterMatch_reflect
    {r m : ℕ} [Nonempty (Fin (r+m))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (a : Fin m) :
    let vHat := fun q => ∫ z, v (-z) * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    let ν := referenceUV_torusOrderedCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr a)
    let f := referenceDensityLiftedSourceCharacter L p
    let S := (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      S * ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  classical
  intro vHat J ν f S
  let G := ReferenceUVSquareTorus L
  let C := referenceDensityQuotientCumulant (r := r) L hL N h n χ
  let P := referenceDensityBareQuotientPotential (r := r) (m := m) v
  let T := referenceDensityBareCharacterTest (r := r) L p
  let x₀ : Fin (2*r+m) := referenceUV_bareSource a
  let μ := referenceUV_pinnedHaar (volume : Measure G) x₀
  have : IsFiniteMeasure μ := by
    let μ' (i : Fin (2*r+m)) : Measure G := if i = x₀ then Measure.dirac 0 else volume
    have (i : Fin (2*r+m)) : IsFiniteMeasure (μ' i) := by
      by_cases hi : i = x₀ <;> simp [μ', hi] <;> infer_instance
    change IsFiniteMeasure (Measure.pi μ')
    infer_instance
  let g (z : (Fin 0 ⊕ Fin m) → G) :=
    ∏ j, referenceDensityTorusCharacter L (-p j) (z (Sum.inr j))
  have hg : Continuous g :=
    continuous_finsetProd _ fun j _ => (referenceDensityTorusCharacter_continuous L _).comp (continuous_apply _)
  have hnorm (z : (Fin 0 ⊕ Fin m) → G) : ‖g z‖ = 1 := by
    simp only [g, norm_prod, character_norm, Finset.prod_const_one]
  have hT : Continuous T :=
    continuous_finsetProd _ fun j _ => (referenceDensityTorusCharacter_continuous L _).comp (continuous_apply _)
  have hC : Continuous C := referenceDensityQuotientCumulant_continuous L hL N h n χ
  have hP : Continuous P :=
    continuous_finsetProd _ fun _ _ => hv.comp ((continuous_apply _).sub (continuous_apply _))
  have hPin : ∀ᵐ z ∂μ, g (referenceDensityRelativeSourcePositions a z) = T z := by
    filter_upwards [ae_pinned_anchor_zero (volume : Measure G) x₀] with z hz
    unfold g T referenceDensityBareCharacterTest
    apply Finset.prod_congr rfl
    intro j _
    change referenceDensityTorusCharacter L (-p j) (z (referenceUV_bareSource j) - z x₀) =
      referenceDensityTorusCharacter L (-p j) (z (referenceUV_bareSource j))
    rw [hz, sub_zero]
  have hRe := referenceDensityOrderedMeasure_pair_eq_quotient (r := r) L hL v hv χ N h n a
    (fun z => (g z).re) (Complex.continuous_re.comp hg)
    (fun z => (Complex.abs_re_le_norm (g z)).trans_eq (hnorm z))
  have hIm := referenceDensityOrderedMeasure_pair_eq_quotient (r := r) L hL v hv χ N h n a
    (fun z => (g z).im) (Complex.continuous_im.comp hg)
    (fun z => (Complex.abs_im_le_norm (g z)).trans_eq (hnorm z))
  let d : ℂ := (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) * (-1 : ℂ)^m
  have hRe' : (∫ᵛ x, (f x).re ∂•ν) = d * ∫ z, ((T z).re • C z) * P z ∂μ := by
    refine hRe.trans (congrArg (d * ·) (integral_congr_ae ?_))
    filter_upwards [hPin] with z hz
    rw [hz]
    rfl
  have hIm' : (∫ᵛ x, (f x).im ∂•ν) = d * ∫ z, ((T z).im • C z) * P z ∂μ := by
    refine hIm.trans (congrArg (d * ·) (integral_congr_ae ?_))
    filter_upwards [hPin] with z hz
    rw [hz]
    rfl
  have hsplit : (∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν =
      d * ∫ z, T z * (P z * C z) ∂μ := by
    rw [hRe', hIm', mul_left_comm Complex.I d, ← mul_add, ← integral_const_mul,
      ← integral_add]
    · apply congrArg (d * ·)
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun z => ?_
      simp only [Complex.real_smul]
      linear_combination (C z * P z) * (Complex.re_add_im (T z))
    · exact (((Complex.continuous_re.comp hT).smul hC).mul hP).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (((Complex.continuous_im.comp hT).smul hC).mul hP)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfull := referenceDensityFullCellPairing_eq_polarizedCoefficient_reflect (r := r)
    L hL N h n hupper hIR v hv χ p
  have htrans (z : Fin (2*r+m) → G) (u : G) : P (fun i => z i+u) = P z := by
    unfold P referenceDensityBareQuotientPotential
    apply Finset.prod_congr rfl
    intro i _
    rw [add_sub_add_right_eq_sub]
  have hrest := referenceDensityFullPairing_eq_pinnedCharacterPairing L x₀
    (referenceUV_bareSource (r := r)) (fun j => -p j) (fun z => P z * C z) (hP.mul hC)
    (fun z u => by
      rw [htrans z u]
      exact congrArg (P z * ·) (referenceDensityQuotientCumulant_translate L hL N h n χ a z u))
  have hfullRest :
      (((L : ℂ)^2)^m * (r.factorial : ℂ)) *
          referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
        (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) * ∫ z, T z * (P z * C z) ∂μ := by
    refine hfull.symm.trans ?_
    change (∫ z, (T z * P z) * C z ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) = _
    simp only [mul_assoc]
    change (∫ z, T z * (P z * C z) ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) =
      (if ∑ j, -p j = 0 then (L : ℂ)^2 else 0) * ∫ z, T z * (P z * C z) ∂μ at hrest
    simpa only [Finset.sum_neg_distrib, neg_eq_zero] using hrest
  rw [hsplit]
  have hArea : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hs : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_pow]; simp
  have hfac : ((L : ℂ)^2)^m * (r.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hArea) hr
  apply (mul_left_cancel₀ hfac)
  rw [hfullRest]
  let A : ℂ := if ∑ j, p j = 0 then (L : ℂ)^2 else 0
  let B : ℂ := ((L : ℂ)^2)^m
  let U : ℂ := r.factorial
  let V : ℂ := m.factorial
  let ε : ℂ := (-1)^m
  let I : ℂ := ∫ z, T z * (P z * C z) ∂μ
  change A * I = B * U * (A * B⁻¹ * V * ε * ((U * V)⁻¹ * ε * I))
  calc
    _ = (B * B⁻¹) * ((U * V) * (U * V)⁻¹) * (ε * ε) * (A * I) := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ hArea), mul_inv_cancel₀ (mul_ne_zero hr hm)]
      change _ = 1 * 1 * ((-1 : ℂ)^m * (-1 : ℂ)^m) * _
      rw [hs]
      simp
    _ = _ := by ring

/-- The even case of `referenceDensityOrderedCharacterMatch_reflect`. -/
theorem referenceDensityOrderedCharacterMatch
    {r m : ℕ} [Nonempty (Fin (r+m))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (heven : ∀ z, v (-z) = v z) (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (a : Fin m) :
    let vHat := fun q => ∫ z, v z * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    let ν := referenceUV_torusOrderedCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr a)
    let f := referenceDensityLiftedSourceCharacter L p
    let S := (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      S * ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  have H := referenceDensityOrderedCharacterMatch_reflect (r := r) L hL N h n hupper hIR v hv χ p a
  simp only [heven] at H
  exact H

end TiltedIsing.Impl.RG
