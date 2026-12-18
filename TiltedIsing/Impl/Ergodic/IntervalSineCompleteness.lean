-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.SineCompleteness
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-! # Completeness on arbitrary intervals

Affine transport of the odd-extension argument to the explicit interval sine
modes of §6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace TiltedIsing.Impl

/-- Nondegenerate affine changes preserve membership in `Lᵖ` on the whole line. -/
theorem memLp_affine_comp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : ℝ → E} (hf : MemLp f p volume) (c a : ℝ) (hc : c ≠ 0) :
    MemLp (fun t => f (c * t + a)) p volume := by
  have ht : MemLp (fun t => f (t + a)) p volume :=
    hf.comp_measurePreserving (measurePreserving_add_right (volume : Measure ℝ) a)
  have hm : MemLp (fun t => f (t + a)) p (Measure.map (c * ·) volume) := by
    rw [Real.map_volume_mul_left hc]
    exact ht.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (measurable_const_mul c).aemeasurable

/-- Pull back an interval `L²` function along its affine unit parametrization. -/
theorem memLp_interval_unitPullback {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    MemLp (fun t => f ((b - a) * t + a)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hi : MemLp ((Ioc a b).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hf
  have hp := (memLp_affine_comp hi (b - a) a (ne_of_gt (sub_pos.mpr hab))).mono_measure
    (Measure.restrict_le_self (s := Ioc (0 : ℝ) 1))
  apply hp.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hx : (b - a) * t + a ∈ Ioc a b := by
    constructor
    · nlinarith [ht.1, sub_pos.mpr hab]
    · nlinarith [ht.2, sub_pos.mpr hab]
  exact indicator_of_mem hx f

/-- Natural positive sine moments imply all integer sine moments vanish. -/
theorem integer_sine_moments_zero_of_positive {f : ℝ → ℝ}
    (h : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, sin (π * (n + 1) * x) * f x) = 0) :
    ∀ n : ℤ, (∫ x in (0 : ℝ)..1, sin (π * n * x) * f x) = 0 := by
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n => simpa [Nat.cast_add, Nat.cast_one] using h n
  | negSucc n =>
    have hp (x : ℝ) : sin (π * (Int.negSucc n : ℝ) * x) * f x =
        -(sin (π * (n + 1) * x) * f x) := by
      rw [Int.cast_negSucc]
      simp only [mul_neg, sin_neg, neg_mul, Nat.cast_add, Nat.cast_one]
    simp_rw [hp]
    rw [intervalIntegral.integral_neg, h, neg_zero]

/-- A real unit-interval function with all positive sine moments zero is zero in `L²`. -/
theorem ae_zero_of_positive_unit_sine_moments_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (h : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, sin (π * (n + 1) * x) * f x) = 0) :
    f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  have hi := integer_sine_moments_zero_of_positive h
  have hc : ∀ n : ℤ, (∫ x in (0 : ℝ)..1, (sin (π * n * x) : ℂ) * (f x : ℂ)) = 0 := by
    intro n
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_complex_ofReal,
      ← intervalIntegral.integral_of_le (by norm_num), hi, Complex.ofReal_zero]
  have hz := ae_zero_of_unit_sine_moments_zero hf.ofReal hc
  filter_upwards [hz] with x hx
  change (f x : ℂ) = 0 at hx
  change f x = 0
  exact Complex.ofReal_eq_zero.mp hx

/-- Completeness criterion for the explicit normalized sine modes on any nondegenerate
bounded interval, obtained by odd extension to the circle Fourier Hilbert basis. -/
theorem ae_zero_of_intervalSineMode_moments_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b)))
    (h : ∀ n : ℕ, (∫ x in a..b, intervalSineMode a b n x * f x) = 0) :
    f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  have hl : 0 < b - a := sub_pos.mpr hab
  have haff (x : ℝ) : (b - a) * ((x - a) / (b - a)) + a = x := by
    field_simp
    ring
  let g := fun t => f ((b - a) * t + a)
  have hgp : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_interval_unitPullback hab hf
  have hgm (n : ℕ) : (∫ t in (0 : ℝ)..1, sin (π * (n + 1) * t) * g t) = 0 := by
    have hchange := integral_interval_unitChange a b hab
      (fun t => sin (π * (n + 1) * t) * g t)
    have hx : (∫ x in a..b, sin (π * (n + 1) * ((x - a) / (b - a))) * f x) = 0 := by
      have hn := h n
      simp only [intervalSineMode, mul_assoc] at hn
      rw [intervalIntegral.integral_const_mul] at hn
      simpa only [mul_assoc] using
        (mul_eq_zero.mp hn).resolve_left (ne_of_gt (sqrt_pos.2 (by positivity)))
    dsimp [g] at hchange
    simp_rw [haff] at hchange
    rw [hx] at hchange
    exact (mul_eq_zero.mp hchange.symm).resolve_left (ne_of_gt hl)
  have hgzero := ae_zero_of_positive_unit_sine_moments_zero hgp hgm
  have hint : (∫ t in (0 : ℝ)..1, g t ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply integral_eq_zero_of_ae
    filter_upwards [hgzero] with t ht
    simp [ht]
  have hchange := integral_interval_unitChange a b hab (fun t => g t ^ 2)
  dsimp [g] at hchange
  simp_rw [haff] at hchange
  have hfzero : (∫ x in a..b, f x ^ 2) = 0 := by
    exact hchange.trans (by rw [hint, mul_zero])
  rw [intervalIntegral.integral_of_le hab.le] at hfzero
  have hsq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf.integrable_sq).mp hfzero
  filter_upwards [hsq] with x hx
  exact sq_eq_zero_iff.mp hx

end TiltedIsing.Impl
