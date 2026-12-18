-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellArea
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The locally integrable logarithm in centered-cell quadrature -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Set RG
open scoped Pointwise

/-- The model singularity in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] is integrable on every
bounded square. The product norm dominates the absolute first coordinate,
whose one-dimensional logarithm is integrable. -/
theorem rgIntegrableOn_log_norm_square (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : ℝ × ℝ => Real.log ‖x‖)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  let I := Icc (-R) R
  let μ := (volume : Measure ℝ).restrict I
  have hlog : Integrable Real.log μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (show -R ≤ R by linarith)).mp
      intervalIntegral.intervalIntegrable_log'
  have hmajor : Integrable (fun x : ℝ × ℝ => |Real.log x.1| + |Real.log R|) (μ.prod μ) :=
    (hlog.abs.comp_fst μ).add (integrable_const _)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine hmajor.mono' (Real.measurable_log.comp measurable_norm).aestronglyMeasurable ?_
  have hfst : ∀ᵐ x : ℝ × ℝ ∂μ.prod μ, x.1 ∈ I :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)
  have hsnd : ∀ᵐ x : ℝ × ℝ ∂μ.prod μ, x.2 ∈ I :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc)
  have hneReal : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0 : ℝ) (μ := volume))
  have hne : ∀ᵐ x : ℝ × ℝ ∂μ.prod μ, x.1 ≠ 0 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_of_ae hneReal)
  filter_upwards [hfst, hsnd, hne] with x hx₁ hx₂ hxne
  have hlower : |x.1| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le x
  have hupper : ‖x‖ ≤ R := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨abs_le.mpr hx₁, abs_le.mpr hx₂⟩
  have hx₁pos := abs_pos.mpr hxne
  have h₁ := Real.log_le_log hx₁pos hlower
  rw [Real.log_abs] at h₁
  have h₂ := Real.log_le_log (hx₁pos.trans_le hlower) hupper
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log x.1), abs_nonneg (Real.log R)],
    by linarith [le_abs_self (Real.log R), abs_nonneg (Real.log x.1)]⟩

/-- The (N^{-2}) Jacobian in the near-zero estimate (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]).
For any lifted near-zero region within a square of radius (R/N),
the integral of the rescaled logarithmic error is bounded by the integral
of the fixed model on the square of radius (R). -/
theorem rgLogNorm_nearZero_scaledIntegral
    (R N : ℝ) (hR : 0 < R) (hN : 0 < N) (U : Set (ℝ × ℝ))
    (hU : U ⊆ Icc (-(R/N)) (R/N) ×ˢ Icc (-(R/N)) (R/N)) :
    (∫ x in U, |Real.log ‖N • x‖|) ≤
      (N^2)⁻¹ * ∫ x in Icc (-R) R ×ˢ Icc (-R) R, |Real.log ‖x‖| := by
  have hscale : N • U ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hx₁,hx₂⟩ := hU hx
    change N*x.1 ∈ Icc (-R) R ∧ N*x.2 ∈ Icc (-R) R
    constructor
    · rw [mem_Icc]
      exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hN).mp (by simpa only [neg_div] using hx₁.1),
        by rw [mul_comm]; exact (le_div_iff₀ hN).mp hx₁.2⟩
    · rw [mem_Icc]
      exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hN).mp (by simpa only [neg_div] using hx₂.1),
        by rw [mul_comm]; exact (le_div_iff₀ hN).mp hx₂.2⟩
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun x : ℝ × ℝ => |Real.log ‖x‖|) U hN]
  simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (rgIntegrableOn_log_norm_square R hR).abs
    (Eventually.of_forall (fun _ => abs_nonneg _)) hscale.eventuallyLE) (by positivity)

/-- The pressure in Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] can be integrated on the
Fourier torus with its ordinary Haar area. The period is `2π` in each
coordinate, so the normalized pressure divides by `(2π)^2`. -/
theorem dispersionPressure_eq_fourierTorusIntegral (D : FourierTorus → ℂ)
    (hD : Measurable D) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    dispersionPressure D =
      (∫ k : FourierTorus, Real.log ‖D k‖) / (2 * Real.pi)^2 := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let I := Icc (-Real.pi) Real.pi
  have hμ : (volume : Measure ℝ).restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) =
      volume.restrict I := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hq := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [hμ] at hq
  have hprod := hq.prod hq
  have hvol : ((volume : Measure ℝ).restrict I).prod (volume.restrict I) =
      (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hvol] at hprod
  have hlog : Measurable (fun k : FourierTorus => Real.log ‖D k‖) :=
    Real.measurable_log.comp hD.norm
  have hi := integral_map (μ := (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I))
    hprod.measurable.aemeasurable hlog.aestronglyMeasurable
  rw [hprod.map_eq, ← Measure.volume_eq_prod] at hi
  unfold dispersionPressure
  rw [hi]
  rfl

end TiltedIsing.Impl.Transfer
