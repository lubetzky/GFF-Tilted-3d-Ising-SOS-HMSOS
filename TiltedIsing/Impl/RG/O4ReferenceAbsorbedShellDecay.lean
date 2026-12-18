-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellLimits
public import TiltedIsing.Impl.RG.ReferenceUVShellDecay
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Scale-uniform spatial decay of the absorbed S5 shell -/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.RG

/-- The spatial multiplier of an S5 shell after kinetic absorption. -/
@[expose] noncomputable def o4SpatialAbsorbedSymbol (h : ℤ) (chirality : Bool) (z : ℂ)
    (q : ℝ × ℝ) : ℂ :=
  referenceDensityShellProfilePropagator h chirality q * o4SpatialAbsorptionFactor h z q

private theorem o4SpatialAbsorbedSymbol_denominator_lower (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (q : ℝ × ℝ) : (1 : ℝ)/2 ≤ ‖1 + z * (honeycombShellCutoff q : ℂ)‖ := by
  obtain ⟨hl,hu⟩ := honeycombShellCutoff_mem_unitInterval q
  have hmul : ‖z * (honeycombShellCutoff q : ℂ)‖ ≤ 1/2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hz
  linarith [norm_one_add_ge (x := z * (honeycombShellCutoff q : ℂ))]

/-- The unit shell has a single factorial-square jet bound on the
entire scalar half-disc and for both chiralities. -/
theorem o4SpatialAbsorbedSymbol_zero_jets :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ chirality,
      ContDiff ℝ ∞ (o4SpatialAbsorbedSymbol 0 chirality z) ∧
      Function.support (o4SpatialAbsorbedSymbol 0 chirality z) ⊆ Metric.closedBall 0 2 ∧
      ∀ q a b, ‖shellMultiPartial (o4SpatialAbsorbedSymbol 0 chirality z) (a,b) q‖ ≤
        A * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨hχ,Aχ,Bχ,hAχ,hBχ,Hχ⟩ := isGevreyTwo_ofReal honeycombShellCutoff_gevreyTwo
  obtain ⟨A₁,B₁,hA₁,hB₁,H₁⟩ := referenceDensityShellProfilePropagator_zero_coordinate_jets true
  obtain ⟨A₂,B₂,hA₂,hB₂,H₂⟩ := referenceDensityShellProfilePropagator_zero_coordinate_jets false
  let A₀ := A₁+A₂
  let R := max (max B₁ B₂) (4*Bχ*(1+(1/2 : ℝ)⁻¹*(1+Aχ)))
  have hA₀ : 0 < A₀ := add_pos hA₁ hA₂
  have hR : 0 < R := hB₁.trans_le ((le_max_left B₁ B₂).trans (le_max_left _ _))
  refine ⟨4*A₀,2*R,by positivity,by positivity,?_⟩
  intro z hz chirality
  let f := referenceDensityShellProfilePropagator 0 chirality
  let d : ℝ × ℝ → ℂ := fun q => 1+z*(honeycombShellCutoff q : ℂ)
  have hd : ContDiff ℝ ∞ d := contDiff_const.add (contDiff_const.mul hχ)
  have hdn (q : ℝ × ℝ) : d q ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1/2).trans_le
      (o4SpatialAbsorbedSymbol_denominator_lower z hz q)))
  have hi : ContDiff ℝ ∞ (fun q => (d q)⁻¹) := hd.inv hdn
  have hf := referenceDensityShellProfilePropagator_zero_contDiff chirality
  have he : o4SpatialAbsorbedSymbol 0 chirality z = fun q => (1+z)*(f q*(d q)⁻¹) := by
    funext q
    simp only [o4SpatialAbsorbedSymbol, o4SpatialAbsorptionFactor, neg_zero, zpow_zero,
      one_smul, f, d, div_eq_mul_inv]
    ring
  rw [he]
  refine ⟨contDiff_const.mul (hf.mul hi), ?_, ?_⟩
  · intro q hq
    by_contra h
    have hnorm : 2 < ‖q‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
    have hcut := referenceDensityShellProfileCutoff_zero_above q
      (hnorm.le.trans (momentumProductNorm_le q))
    exact hq (by simp [f, referenceDensityShellProfilePropagator, hcut])
  · intro q a b
    have hdjet (i k : ℕ) : ‖shellMultiPartial d (i,k) q‖ ≤
        (1+Aχ)*Bχ^(i+k)*(Nat.factorial (i+k) : ℝ)^2 := by
      by_cases hik : i+k = 0
      · have hi₀ : i = 0 := by omega
        have hk₀ : k = 0 := by omega
        subst i k
        simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.add_zero,
          pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, d]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        have hzero : ‖(honeycombShellCutoff q : ℂ)‖ ≤ Aχ := by
          simpa using Hχ 0 q
        exact add_le_add le_rfl
          ((mul_le_of_le_one_left (norm_nonneg _) (hz.trans (by norm_num))).trans hzero)
      · rw [shellMultiPartial_add_const_mul contDiff_const hχ,
          congrFun (shellMultiPartial_const i k 1 (Nat.pos_of_ne_zero hik)) q, zero_add, norm_mul]
        have hder := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχ.contDiffOn q
          (mem_univ q) i k).trans (Hχ (i+k) q)
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hz.trans (by norm_num))).trans hder).trans
          (by gcongr; linarith)
    have hinv (i k : ℕ) : ‖shellMultiPartial (fun y => (d y)⁻¹) (i,k) q‖ ≤
        2*R^(i+k)*(Nat.factorial (i+k) : ℝ)^2 := by
      have h := shellMultiPartial_inverse_gevreyTwo isOpen_univ hd.contDiffOn
        (fun y _ => hdn y) q (mem_univ q) (1/2) (1+Aχ) Bχ (by norm_num) (by positivity)
        hBχ (o4SpatialAbsorbedSymbol_denominator_lower z hz q) hdjet i k
      refine h.trans ?_
      rw [show (1/2 : ℝ)⁻¹ = 2 by norm_num]
      gcongr
      simpa only [R, inv_div, div_one] using
        (le_max_right (max B₁ B₂) (4*Bχ*(1+(1/2 : ℝ)⁻¹*(1+Aχ))))
    have hfjet (i k : ℕ) : ‖shellMultiPartial f (i,k) q‖ ≤
        A₀*R^(i+k)*(Nat.factorial (i+k) : ℝ)^2 := by
      cases chirality
      · refine (H₂ q i k).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (le_add_of_nonneg_left hA₁.le)
          (pow_le_pow_left₀ hB₂.le ((le_max_right B₁ B₂).trans (le_max_left _ _)) _)
          (by positivity) hA₀.le
      · refine (H₁ q i k).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (le_add_of_nonneg_right hA₂.le)
          (pow_le_pow_left₀ hB₁.le ((le_max_left B₁ B₂).trans (le_max_left _ _)) _)
          (by positivity) hA₀.le
    rw [shellMultiPartial_const_mul (hf.mul hi), norm_mul]
    have hz' : ‖1+z‖ ≤ 2 := by
      have h := norm_add_le (1 : ℂ) z
      rw [norm_one] at h
      linarith
    have hmul := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn hi.contDiffOn
      q (mem_univ q) A₀ 2 R hA₀.le (by norm_num) hR.le hfjet hinv a b
    exact (mul_le_mul hz' hmul (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Kinetic absorption keeps the exact dyadic dilation of the shell. -/
theorem o4SpatialAbsorbedSymbol_rescale (h : ℤ) (chirality : Bool) (z : ℂ)
    (q : ℝ × ℝ) :
    o4SpatialAbsorbedSymbol h chirality z q =
      ((2 : ℝ)^(-h) : ℂ) * o4SpatialAbsorbedSymbol 0 chirality z ((2 : ℝ)^(-h) • q) := by
  rw [o4SpatialAbsorbedSymbol, referenceDensityShellProfilePropagator_rescale]
  simp only [o4SpatialAbsorbedSymbol, o4SpatialAbsorptionFactor, neg_zero,
    zpow_zero, one_smul, mul_assoc]

/-- The spatial derivative of order `a+b` gains one shell power
per derivative. The constants are fixed before the scale, chirality and
scalar on the half-disc. The momentum convention includes the Fourier
factors of the kinetic subtraction. -/
theorem o4SpatialAbsorbedSymbol_momentum_inverse_fourier_decay (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (h : ℤ) chirality x,
      ‖shellInverseFourierInterpolation
        (fun q => infraredMomentumPower a b q * o4SpatialAbsorbedSymbol h chirality z q) x‖ ≤
        C * ((2 : ℝ)^h)^(1+(a+b)) * Real.exp (-c * Real.sqrt ((2 : ℝ)^h * ‖x‖)) := by
  obtain ⟨A,B,hA,hB,H⟩ := o4SpatialAbsorbedSymbol_zero_jets
  obtain ⟨C,c,hC,hc,HF⟩ := shellRescaled_momentumPower_uniform_fourier_decay
    2 A B (by norm_num) hA hB a b
  refine ⟨((2*Real.pi)^2)⁻¹*C, c / Real.sqrt (2*Real.pi*Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro z hz h chirality x
  obtain ⟨hsm,hsupp,hjet⟩ := H z hz chirality
  let f := o4SpatialAbsorbedSymbol 0 chirality z
  have hdec := HF f hsm hsupp hjet
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hscale (q : ℝ × ℝ) :
      o4SpatialAbsorbedSymbol h chirality z (s • q) = (s : ℂ)⁻¹ * f q := by
    have hcast : ((2 : ℝ)^(-h) : ℂ) = (s : ℂ)⁻¹ := by
      change ((2 : ℂ)^(-h)) = (((2 : ℝ)^h : ℝ) : ℂ)⁻¹
      rw [Complex.ofReal_zpow]
      norm_num [zpow_neg]
    rw [o4SpatialAbsorbedSymbol_rescale, hcast, zpow_neg, smul_smul]
    change _ * f ((s⁻¹*s) • q) = _
    rw [inv_mul_cancel₀ hs.ne', one_smul]
  rw [shellInverseFourierInterpolation_momentum_rescale _ s hs]
  have he : (fun q => infraredMomentumPower a b q *
        o4SpatialAbsorbedSymbol h chirality z (s • q)) =
      fun q => (s : ℂ)⁻¹ * (infraredMomentumPower a b q * f q) := by
    funext q
    rw [hscale]
    ring
  rw [he, shellInverseFourierInterpolation_const_mul,
    show (2+(a+b)) = (1+(a+b))+1 by omega, pow_succ]
  have hcancel (y : ℂ) :
      (s : ℂ)^(1+(a+b)) * (s : ℂ) * ((s : ℂ)⁻¹*y) = (s : ℂ)^(1+(a+b))*y := by
    rw [mul_assoc ((s : ℂ)^(1+(a+b))), ← mul_assoc (s : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]
  rw [hcancel]
  refine (infrared_scaledInverse_bound hC hc hdec s hs (1+(a+b)) x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le)
  exact mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr (by positivity))

/-- The absorbed position shell has the scale prefactor and
stretched-exponential decay of the bare shell. -/
theorem o4SpatialAbsorbedSymbol_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (h : ℤ) chirality x,
      ‖shellInverseFourierInterpolation (o4SpatialAbsorbedSymbol h chirality z) x‖ ≤
        C * (2 : ℝ)^h * Real.exp (-c * Real.sqrt ((2 : ℝ)^h * ‖x‖)) := by
  simpa [infraredMomentumPower] using o4SpatialAbsorbedSymbol_momentum_inverse_fourier_decay 0 0

end TiltedIsing.Impl.RG
