-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFourierIntegral
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedShellSequence
public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenRiemann
import Mathlib.Tactic

/-! # Adapted ultraviolet shell multipliers

The infrared shells indexed by natural numbers do not include the positive
indices in the planar ultraviolet band.  This file extends the same fixed
initial-frame covariance identity to every integer shell index.  It does not
identify the interacting endpoint measures.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The shell numerator at an integer dyadic index in the fixed adapted frame. -/
@[expose] noncomputable def referencePlanar_adaptedIntegerShellCutoff
    (D : AdaptedInfraredCutoffData) (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  D.shell.chi ((2 : ℝ) ^ (-h) • D.A ((infraredScale D.shell 0)⁻¹ • q)) -
    D.shell.chi ((2 : ℝ) ^ (-(h - 1)) • D.A ((infraredScale D.shell 0)⁻¹ • q))

/-- The covariance multiplier transports at every integer shell index, in
particular at the positive indices of the ultraviolet band. -/
theorem referencePlanar_adapted_integerShellMultiplier
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (h : ℤ) (q : ℝ × ℝ) (chirality : Bool) :
    (referencePlanar_adaptedIntegerShellCutoff D h q : ℂ) /
        linearDispersion D.shell (if chirality then 0 else 1) q =
      ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        referenceDensityShellProfilePropagator h chirality
          (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  let s := infraredScale D.shell 0
  have hs : s ≠ 0 := ne_of_gt (by simp [s, infraredScale, D.shell.dStar.property])
  have hA : D.A q = s • D.A (s⁻¹ • q) := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hc : referencePlanar_adaptedIntegerShellCutoff D h q =
      referenceDensityShellProfileCutoff h (D.A (s⁻¹ • q)) := by
    simp [referencePlanar_adaptedIntegerShellCutoff, referenceDensityShellProfileCutoff, hχ, s]
  rw [hc]
  cases chirality <;>
    simp only [Bool.false_eq_true, ↓reduceIte, referenceDensityShellProfilePropagator]
  · rw [(referencePlanar_adapted_linearDispersion D q).2, hA]
    have hd : referenceDensityShellDispersion false (s • D.A (s⁻¹ • q)) =
        (s : ℂ) * referenceDensityShellDispersion false (D.A (s⁻¹ • q)) := by
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
      ring
    rw [hd]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [(referencePlanar_adapted_linearDispersion D q).1, hA]
    have hd : referenceDensityShellDispersion true (s • D.A (s⁻¹ • q)) =
        (s : ℂ) * referenceDensityShellDispersion true (D.A (s⁻¹ • q)) := by
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
      ring
    rw [hd]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The corresponding Fourier integral includes the fixed frame Jacobian. -/
theorem referencePlanar_adapted_fourierIntegerShell
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (h : ℤ) (chirality : Bool) (f : (ℝ × ℝ) → ℂ)
    (hf : StronglyMeasurable (fun k => f k *
      referenceDensityShellProfilePropagator h chirality k)) :
    (∫ q, f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
      ((referencePlanar_adaptedIntegerShellCutoff D h q : ℂ) /
        linearDispersion D.shell (if chirality then 0 else 1) q)) =
      ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        ((infraredScale D.shell 0)^2 /
          |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
            ∫ k, f k * referenceDensityShellProfilePropagator h chirality k := by
  have hs : 0 < infraredScale D.shell 0 := by
    simp [infraredScale, D.shell.dStar.property]
  calc
    _ = ∫ q, ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        (f (D.A ((infraredScale D.shell 0)⁻¹ • q)) *
          referenceDensityShellProfilePropagator h chirality
            (D.A ((infraredScale D.shell 0)⁻¹ • q))) := by
      apply integral_congr_ae
      filter_upwards with q
      rw [referencePlanar_adapted_integerShellMultiplier D hχ h q chirality]
      ring
    _ = _ := by
      rw [integral_const_mul, referencePlanar_adapted_fourierIntegral D _ hs _ hf]

/-- The integer-index adapted shell specializes to the existing infrared
shell at index `-j`. -/
theorem referencePlanar_adaptedIntegerShellCutoff_neg
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (j : ℕ) (q : ℝ × ℝ) :
    referencePlanar_adaptedIntegerShellCutoff D (-(j : ℤ)) q =
      adaptedInfraredShellCutoff D j q := by
  rw [referencePlanar_shellCutoff_adapted D hχ]
  simp [referencePlanar_adaptedIntegerShellCutoff, referenceDensityShellProfileCutoff, hχ]

/-- The ultraviolet spatial band, written in the fixed adapted Fourier
frame, is a scalar multiple of the planar reference band. The phase is
expressed in the unit frame and the sum uses exactly the indices in
`referencePlanar_spatialBand`. -/
theorem referencePlanar_adapted_spatialBand_of_measurable
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (h : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ)
    (hf : ∀ j ∈ Finset.range n, StronglyMeasurable (fun k =>
      Complex.exp (Complex.I * ((momentumPairing k (-x) : ℝ) : ℂ)) *
        referenceDensityShellProfilePropagator (h + 1 + (j : ℤ)) chirality k)) :
    (∑ j ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q, Complex.exp (Complex.I *
        ((momentumPairing (D.A ((infraredScale D.shell 0)⁻¹ • q)) (-x) : ℝ) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (j : ℤ)) q : ℂ) /
          linearDispersion D.shell (if chirality then 0 else 1) q)) =
      ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        (((infraredScale D.shell 0)^2 /
          |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
            referencePlanar_spatialBand h n chirality x) := by
  unfold referencePlanar_spatialBand
  rw [Finset.smul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [referencePlanar_adapted_fourierIntegerShell D hχ _ chirality _ (hf j hj)]
  unfold shellInverseFourierInterpolation
  rw [integral_congr_ae (Filter.Eventually.of_forall (fun k => mul_comm _ _))]
  rw [← Measure.volume_eq_prod ℝ ℝ]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- The measurability needed in the spatial-band identity follows from the
smooth shell multiplier and the continuous Fourier phase. -/
theorem referencePlanar_fourierShell_stronglyMeasurable
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    StronglyMeasurable (fun k =>
      Complex.exp (Complex.I * ((momentumPairing k (-x) : ℝ) : ℂ)) *
        referenceDensityShellProfilePropagator h chirality k) := by
  apply Continuous.stronglyMeasurable
  apply Continuous.mul _ (referenceDensityShellProfilePropagator_contDiff h chirality).continuous
  unfold momentumPairing
  fun_prop

end TiltedIsing.Impl.RG
