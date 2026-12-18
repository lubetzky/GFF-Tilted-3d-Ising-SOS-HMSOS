-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.RectangleSine
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Fourier uniqueness for the sine completeness argument

Odd extension to the circle Fourier Hilbert basis is the completeness route
specified for the Dirichlet modes of §6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open MeasureTheory Real Set
open scoped BigOperators

namespace TiltedIsing.Impl

/-- Fourier uniqueness on a bounded interval, obtained from the actual circle Hilbert
basis through Parseval. This form is convenient for odd extensions. -/
theorem ae_zero_of_fourierCoeffOn_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b)))
    (hcoeff : ∀ n : ℤ, fourierCoeffOn hab f n = 0) :
    f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  have hp := tsum_sq_fourierCoeffOn hab hf
  simp only [hcoeff, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero, smul_eq_mul] at hp
  have hint : (∫ x in a..b, ‖f x‖ ^ 2) = 0 := by
    exact (mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (ne_of_gt (sub_pos.mpr hab)))
  rw [intervalIntegral.integral_of_le hab.le] at hint
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) hfi).mp hint
  filter_upwards [hzero] with x hx
  simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hx

/-- The zero-extended restriction to the open unit interval. -/
noncomputable def unitInteriorExtension (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator f

/-- Odd extension of a unit-interval function. It has support in `(-1,1)`, so the
fundamental-domain endpoints do not introduce any exceptional point values. -/
noncomputable def unitOddExtension (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  unitInteriorExtension f x - unitInteriorExtension f (-x)

/-- The odd extension is exactly odd on its entire carrier. -/
theorem unitOddExtension_neg (f : ℝ → ℂ) (x : ℝ) :
    unitOddExtension f (-x) = -unitOddExtension f x := by
  simp [unitOddExtension]

/-- The odd extension agrees with the original function inside the unit interval. -/
theorem unitOddExtension_of_mem {f : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitOddExtension f x = f x := by
  have hn : -x ∉ Ioo (0 : ℝ) 1 := by
    intro hn
    linarith [hx.1, hn.1]
  simp [unitOddExtension, unitInteriorExtension, hx, hn]

/-- The odd extension vanishes outside its symmetric fundamental interval. -/
theorem unitOddExtension_eq_zero {f : ℝ → ℂ} {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) :
    unitOddExtension f x = 0 := by
  have hp : x ∉ Ioo (0 : ℝ) 1 := by
    intro hp
    exact hx ⟨by linarith [hp.1], hp.2⟩
  have hn : -x ∉ Ioo (0 : ℝ) 1 := by
    intro hn
    exact hx ⟨by linarith [hn.2], by linarith [hn.1]⟩
  simp [unitOddExtension, unitInteriorExtension, hp, hn]

/-- Odd extension preserves square integrability, both globally after zero extension
and on the symmetric fundamental interval. -/
theorem memLp_unitOddExtension {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    MemLp (unitOddExtension f) 2 volume := by
  have ho : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf
  have hi : MemLp (unitInteriorExtension f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr ho
  exact hi.sub (hi.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ)))


private theorem unitOddExtension_intervalIntegrable {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) (a b : ℝ) :
    IntervalIntegrable (unitOddExtension f) volume a b := by
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp [uIoc]⟩
  rw [intervalIntegrable_iff]
  exact ((memLp_unitOddExtension hf).mono_measure Measure.restrict_le_self).integrable
    (by norm_num)

/-- Fold a symmetric interval integral onto its positive half. -/
theorem integral_symmetric_fold {G : ℝ → ℂ}
    (h₁ : IntervalIntegrable G volume (-1) 0)
    (h₂ : IntervalIntegrable G volume 0 1) :
    (∫ x in (-1 : ℝ)..1, G x) = ∫ x in (0 : ℝ)..1, G (-x) + G x := by
  have hn : IntervalIntegrable (fun x => G (-x)) volume 0 1 := by
    simpa using ((IntervalIntegrable.iff_comp_neg (a := (-1 : ℝ)) (b := 0)).mp h₁).symm
  rw [intervalIntegral.integral_add hn h₂, intervalIntegral.integral_comp_neg]
  simpa using (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

/-- Fourier character on the symmetric interval of length two, in real trigonometric form. -/
noncomputable def unitFourierCharacter (n : ℤ) (x : ℝ) : ℂ :=
  (cos (π * n * x) : ℂ) - (sin (π * n * x) : ℂ) * Complex.I

private theorem continuous_unitFourierCharacter (n : ℤ) : Continuous (unitFourierCharacter n) := by
  unfold unitFourierCharacter
  fun_prop

/-- The trigonometric character has exactly Mathlib's circle normalization. -/
theorem unitFourierCharacter_eq_fourier (n : ℤ) (x : ℝ) :
    unitFourierCharacter n x = fourier (-n) (x : AddCircle (2 : ℝ)) := by
  rw [fourier_coe_apply]
  have he : (2 * π * Complex.I * (-n : ℤ) * x / (2 : ℝ) : ℂ) =
      ((-(π * n * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
  simp [unitFourierCharacter, sub_eq_add_neg]

/-- Vanishing sine moments force all Fourier coefficients of the odd extension to vanish.
This supplies the Fourier Hilbert-basis input for sine completeness. -/
theorem fourierCoeffOn_unitOddExtension_zero {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hsine : ∀ n : ℤ, (∫ x in (0 : ℝ)..1, (sin (π * n * x) : ℂ) * f x) = 0)
    (n : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (unitOddExtension f) n = 0 := by
  let G := fun x => unitFourierCharacter n x * unitOddExtension f x
  have hG (a b : ℝ) : IntervalIntegrable G volume a b :=
    (unitOddExtension_intervalIntegrable hf a b).continuousOn_mul
      (continuous_unitFourierCharacter n).continuousOn
  have hfold := integral_symmetric_fold (hG (-1) 0) (hG 0 1)
  have hpoint (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      G (-x) + G x = (-(2 : ℂ) * Complex.I) * ((sin (π * n * x) : ℂ) * f x) := by
    dsimp [G]
    rw [unitOddExtension_neg, unitOddExtension_of_mem hx]
    simp only [unitFourierCharacter, mul_neg, cos_neg, sin_neg, Complex.ofReal_neg]
    ring
  have hzero : (∫ x in (-1 : ℝ)..1, G x) = 0 := by
    rw [hfold, intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hpoint,
      intervalIntegral.integral_const_mul, hsine, mul_zero]
  rw [fourierCoeffOn_eq_integral]
  have heq : (∫ x in (-1 : ℝ)..1,
      fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • unitOddExtension f x) =
        ∫ x in (-1 : ℝ)..1, G x := by
    have hp : (1 - (-1 : ℝ)) = 2 := by norm_num
    rw [hp]
    simp only [← unitFourierCharacter_eq_fourier, smul_eq_mul]
    rfl
  rw [heq, hzero, smul_zero]

/-- Complex-valued unit-interval sine uniqueness, proved by odd extension and circle
Fourier Parseval. In particular it applies to real functions by their standard embedding. -/
theorem ae_zero_of_unit_sine_moments_zero {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hsine : ∀ n : ℤ, (∫ x in (0 : ℝ)..1, (sin (π * n * x) : ℂ) * f x) = 0) :
    f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  have hodd := ae_zero_of_fourierCoeffOn_zero (by norm_num : (-1 : ℝ) < 1)
    ((memLp_unitOddExtension hf).mono_measure Measure.restrict_le_self)
    (fourierCoeffOn_unitOddExtension_zero hf hsine)
  have hsub : (Ioo (0 : ℝ) 1) ⊆ Ioc (-1 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
  have hodd' := ae_mono (Measure.restrict_mono hsub le_rfl) hodd
  have hzero : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hodd', ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa [unitOddExtension_of_mem hmem] using hx
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hzero

end TiltedIsing.Impl

