-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLocal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Weighted absolute bounds for integrated Taylor rows
 The Taylor parameter is integrated before the
output lattice index is summed. Tonelli and the Bochner norm inequality
justify this order without a separately assumed summable envelope.
Extended nonnegative masses retain convergence information.
-/

public section
open Classical MeasureTheory
open scoped ENNReal NNReal
namespace TiltedIsing.Impl.RG

/-- An integrable uniform row mass bounds the weighted absolute output
mass after Bochner integration. This is the sum/integral inequality
used for each of the four Taylor branches. -/
theorem jetWeightedIntegralRow_bound {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (F : ι → Ω → ℂ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (w : ι → ENNReal)
    (g : Ω → ENNReal) (hrow : ∀ᵐ t ∂μ, ∑' i, w i * ‖F i t‖ₑ ≤ g t) :
    (∑' i, w i * ‖∫ t, F i t ∂μ‖ₑ) ≤ ∫⁻ t, g t ∂μ := by
  calc
    _ ≤ ∑' i, w i * ∫⁻ t, ‖F i t‖ₑ ∂μ :=
      ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _)
    _ = ∑' i, ∫⁻ t, w i * ‖F i t‖ₑ ∂μ := by
      apply tsum_congr
      intro i
      exact (lintegral_const_mul'' (w i) (hF i).enorm).symm
    _ = ∫⁻ t, ∑' i, w i * ‖F i t‖ₑ ∂μ :=
      (lintegral_tsum (fun i => aemeasurable_const.mul (hF i).enorm)).symm
    _ ≤ _ := lintegral_mono_ae hrow

/-- A scale-uniform sampling row constant remains the same after an
interpolation integral; only the mass of the parameter measure is paid. -/
theorem jetWeightedIntegralRow_const_bound {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (F : ι → Ω → ℂ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (w : ι → ENNReal)
    (C : ENNReal) (hrow : ∀ᵐ t ∂μ, ∑' i, w i * ‖F i t‖ₑ ≤ C) :
    (∑' i, w i * ‖∫ t, F i t ∂μ‖ₑ) ≤ C * μ Set.univ := by
  simpa only [lintegral_const] using jetWeightedIntegralRow_bound μ F hF w (fun _ => C) hrow

end TiltedIsing.Impl.RG
