-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickRegionClasses
import TiltedIsing.Impl.RG.JetKernelLowConvolution
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Tactic

/-!
# Sampling on the exact adapted low region

The physical external cutoff is the existing Gevrey profile composed
with the linear adaptation. The source chart margin keeps its whole
support away from the torus faces, so the smooth-filter identity gives
sampling at each real position.
-/

public section
open MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Adapt the external cutoff in physical lattice momentum coordinates. -/
@[expose] noncomputable def jetAdaptedExternalCutoff
    (D : AdaptedInfraredCutoffData) (h : ℕ) (q : ℝ × ℝ) : ℂ :=
  renormalizedExternalCutoff D.shell h (D.A q)

/-- The adapted cutoff is smooth and zero on the chart faces under
the manuscript's no-alias margin. -/
theorem jetAdaptedExternalCutoff_chart_boundary_zero
    (D : AdaptedInfraredCutoffData) (h : ℕ)
    (hmargin : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) < Real.pi)
    (u : Fin 2 → ℝ) (hu : ∃ i, 1 / 2 ≤ |u i|) :
    infraredUnitChart (jetAdaptedExternalCutoff D h) u = 0 := by
  by_contra hne
  let q : ℂ := ⟨2 * Real.pi * u 0, 2 * Real.pi * u 1⟩
  have hcut : renormalizedExternalCutoff D.shell h (D.A (q.re, q.im)) ≠ 0 := hne
  have hlow := renormalizedExternalCutoff_euclidean_support D.shell h _ hcut
  have hnorm := (jetShell_norm_le_adaptedMomentumInverse D q).trans
    (mul_le_mul_of_nonneg_left hlow.le (norm_nonneg _))
  have hpi : Real.pi ≤ ‖q‖ := by
    obtain ⟨i, hi⟩ := hu
    have hmul : Real.pi ≤ (2 * Real.pi) * |u i| := by
      have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    fin_cases i
    · change Real.pi ≤ (2 * Real.pi) * |u 0| at hmul
      have hh : |2 * Real.pi * u 0| ≤ ‖q‖ := Complex.abs_re_le_norm q
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hh
      exact hmul.trans hh
    · change Real.pi ≤ (2 * Real.pi) * |u 1| at hmul
      have hh : |2 * Real.pi * u 1| ≤ ‖q‖ := Complex.abs_im_le_norm q
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hh
      exact hmul.trans hh
  exact (hpi.trans hnorm).not_gt hmargin

/-- The adapted cutoff evaluates to one on either signed momentum
of every low field in the exact adapted region. -/
theorem jetAdaptedExternalCutoff_one_of_lowRegion
    (D : AdaptedInfraredCutoffData) (h : ℕ) (α : Fin 4) {q : ℂ}
    (hq : q ∈ jetAdaptedLowRegion D h) :
    jetAdaptedExternalCutoff D h (jetSignedCoordinates α q) = 1 := by
  apply renormalizedExternalCutoff_one
  have hh := (momentumProductNorm_le (D.A (q.re, q.im))).trans hq
  have hs : jetSignedCoordinates α q = jetLabelSign α • (q.re, q.im) := rfl
  rw [hs, map_smul, norm_smul, Real.norm_eq_abs]
  have ha : |jetLabelSign α| = 1 := by unfold jetLabelSign; split_ifs <;> norm_num
  rw [ha, one_mul]
  exact hh

/-- The sampling identity on the actual adapted shell region, with exact real-offset
sampling and no enlargement of spectral support. In particular it
applies to each jet of an actual adapted shell slice. -/
theorem JetLowFunction.sampling_adapted
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (D : AdaptedInfraredCutoffData)
    (h : ℕ) (hR : R ≤ Real.pi)
    (hmargin : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) < Real.pi)
    (hφ : ∀ᵐ q ∂φ.spectralMeasure, q ∈ jetAdaptedLowRegion D h) (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D h)
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) (φ.value z) := by
  have hf : ContDiff ℝ ∞ (jetAdaptedExternalCutoff D h) :=
    (renormalizedExternalCutoff_contDiff D.shell h).comp D.A.toContinuousLinearMap.contDiff
  have hh := φ.smoothFilter_hasSum hR (jetAdaptedExternalCutoff D h) hf
    (jetAdaptedExternalCutoff_chart_boundary_zero D h hmargin) z
  rw [φ.value_eq_integral_phase]
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [hφ] with q hq
  rw [jetAdaptedExternalCutoff_one_of_lowRegion D h α hq, one_mul]

/-- The natural enclosing radius and every spectral jet are covered
by the same adapted chart margin. -/
theorem JetLowFunction.jet_sampling_adapted
    {α : Fin 4} (D : AdaptedInfraredCutoffData) (h : ℕ)
    (φ : JetLowFunction (‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) α)
    (hmargin : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) < Real.pi)
    (hφ : ∀ᵐ q ∂φ.spectralMeasure, q ∈ jetAdaptedLowRegion D h)
    (m : JetMultiIndex) (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D h)
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.jet m).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) ((φ.jet m).value z) := by
  have hs : 0 ≤ infraredScale D.shell h :=
    (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ h)).le
  have hR := (mul_le_mul_of_nonneg_left
    (show 2 * infraredScale D.shell h ≤ 4 * infraredScale D.shell h by linarith)
    (norm_nonneg (jetAdaptedMomentumInverse D))).trans hmargin.le
  apply (φ.jet m).sampling_adapted D h hR hmargin _ z
  rwa [(jetKernelOneStep_jet_spectrum φ m).1]

end TiltedIsing.Impl.RG
