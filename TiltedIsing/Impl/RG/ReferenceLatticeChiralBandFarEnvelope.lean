-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandMass
import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
import TiltedIsing.Impl.RG.ReferenceLatticeTorusImage
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellUnfolding
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # A common periodized envelope away from the diagonal, -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A stretched exponential with a fixed decay length, periodized without the
antiperiodic signs. -/
noncomputable def referenceLatticeChiralFarEnvelope
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' n : ℤ × ℤ, ENNReal.ofReal
    (Real.exp (-a * Real.sqrt (momentumNorm (-x + referenceLatticePeriodHom B n))))

private theorem planarEnvelope_measurable (a : ℝ) :
    Measurable (fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm x)))) := by
  apply Measurable.ennreal_ofReal
  unfold momentumNorm
  fun_prop

/-- The envelope is measurable, including before imposing any shape bounds. -/
theorem referenceLatticeChiralFarEnvelope_measurable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) :
    Measurable (referenceLatticeChiralFarEnvelope B a) := by
  apply Measurable.tsum
  intro n
  exact (planarEnvelope_measurable a).comp (measurable_id.neg.add measurable_const)

/-- The translated envelope has finite cell mass, with a profile-only
constant on every physical period lattice. -/
theorem referenceLatticeChiralFarEnvelope_translated_mass
    (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ hB : B.det ≠ 0,
      ∀ y : ℝ × ℝ,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        referenceLatticeChiralFarEnvelope B a (x - y)) = D := by
  refine ⟨∫⁻ x : ℝ × ℝ, ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm x))), ?_, ?_⟩
  · have hI : Integrable (fun x : ℝ × ℝ => Real.exp (-a * Real.sqrt ‖x‖)) := by
      rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
        (f := fun r : ℝ => Real.exp (-a * Real.sqrt r))]
      simpa only [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, Nat.reduceSub, pow_one,
        smul_eq_mul, Real.rpow_one, ← Real.sqrt_eq_rpow] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := 1)
          (by norm_num) (by norm_num) ha)
    refine lt_of_le_of_lt (b := ∫⁻ x : ℝ × ℝ, ENNReal.ofReal
      (Real.exp (-a * Real.sqrt ‖x‖))) (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) ?_
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (momentumProductNorm_le x)) (by linarith)
    · exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        fun _ => (Real.exp_pos _).le)).mp hI.hasFiniteIntegral
  · intro B hB y
    exact referenceLatticePeriod_lintegral_reflected_images_sub B hB _
      (planarEnvelope_measurable a) y

private theorem far_scale_decay {a s r : ℝ} (ha : 0 < a) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    s * Real.exp (-(2 * a) * Real.sqrt (s * r)) ≤
      (24 / a ^ 4) * s⁻¹ * Real.exp (-a * Real.sqrt r) := by
  have hs₀ : 0 < s := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have h₁ : Real.sqrt s ≤ Real.sqrt (s * r) := Real.sqrt_le_sqrt (by nlinarith)
  have h₂ : Real.sqrt r ≤ Real.sqrt (s * r) := Real.sqrt_le_sqrt (by nlinarith)
  have he : Real.exp (-(2 * a) * Real.sqrt (s * r)) ≤
      Real.exp (-a * Real.sqrt s) * Real.exp (-a * Real.sqrt r) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt s)
    (show 0 ≤ a * Real.sqrt s by positivity) 4
  have ht : (Real.sqrt s) ^ 4 = s ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hs₀.le]
  rw [mul_pow, ht] at hp
  norm_num at hp
  have hb : s * Real.exp (-a * Real.sqrt s) ≤ (24 / a ^ 4) * s⁻¹ := by
    rw [show -a * Real.sqrt s = -(a * Real.sqrt s) by ring, Real.exp_neg, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hs₀]
    have hp' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a ^ 4)]
    nlinarith
  calc
    _ ≤ s * (Real.exp (-a * Real.sqrt s) * Real.exp (-a * Real.sqrt r)) :=
      mul_le_mul_of_nonneg_left he hs₀.le
    _ = (s * Real.exp (-a * Real.sqrt s)) * Real.exp (-a * Real.sqrt r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

/-- On points separated from every period image by at least one physical
unit, all high bands have a common integrable envelope with the inverse
lower-scale factor retained. -/
theorem referenceLatticeChiralBandKernel_far_enorm_le
    (χ : ReferenceLatticeProfile) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ N M : ℕ, ∀ ω : Bool, ∀ x : ℝ × ℝ,
      (∀ n : ℤ × ℤ, 1 ≤ momentumNorm (-x + referenceLatticePeriodHom B n)) →
      ‖referenceLatticeChiralBandKernel χ B N M ω x‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(M : ℤ))) * referenceLatticeChiralFarEnvelope B a x := by
  obtain ⟨C₀, c, hC₀, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let a := c / 2
  let C := C₀ * (24 / a ^ 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a, C, ha, hC, ?_⟩
  intro B N M ω x hx
  let H := Finset.Icc ((M : ℤ) + 1) (N : ℤ)
  let E := referenceLatticeChiralFarEnvelope B a x
  have hpoint (h : ℤ) (hh : h ∈ H) :
      ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-h)) * E := by
    let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
    change ‖∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
      F (-x + referenceLatticePeriodHom B n)‖ₑ ≤ _
    dsimp only [E, referenceLatticeChiralFarEnvelope]
    rw [← ENNReal.tsum_mul_left]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_)
    rw [enorm_mul, ← ofReal_norm (referenceDensityTorusImageSign n),
      referenceLattice_imageSign_norm, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hs : 1 ≤ (2 : ℝ) ^ h := one_le_zpow₀ (by norm_num) (by
      have := (Finset.mem_Icc.mp hh).1
      omega)
    let r := momentumNorm (-x + referenceLatticePeriodHom B n)
    have hd := hdec h ω (-x + referenceLatticePeriodHom B n)
    change ‖F (-x + referenceLatticePeriodHom B n)‖ ≤
      C₀ * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * r)) at hd
    have hf := far_scale_decay ha hs (hx n)
    rw [show 2 * a = c by dsimp [a]; ring] at hf
    calc
      _ ≤ _ := hd
      _ = C₀ * ((2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * r))) := by ring
      _ ≤ C₀ * ((24 / a ^ 4) * ((2 : ℝ) ^ h)⁻¹ * Real.exp (-a * Real.sqrt r)) :=
        mul_le_mul_of_nonneg_left hf hC₀.le
      _ = _ := by rw [zpow_neg]; dsimp [C, r]; ring
  unfold referenceLatticeChiralBandKernel
  calc
    _ ≤ ∑ h ∈ H, ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ h ∈ H, ENNReal.ofReal (C * (2 : ℝ) ^ (-h)) * E := Finset.sum_le_sum hpoint
    _ = ENNReal.ofReal (C * ∑ h ∈ H, (2 : ℝ) ^ (-h)) * E := by
      rw [← Finset.sum_mul, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    _ ≤ _ := by
      gcongr
      exact referenceLatticeChiralBand_inverse_scale_sum_le M N

end TiltedIsing.Impl.RG
