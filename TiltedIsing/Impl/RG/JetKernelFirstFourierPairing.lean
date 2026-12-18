-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLatticeConvolution
public import TiltedIsing.Impl.RG.JetKernelFormPairing
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
# Pairing the freely summed first low leg without a density assumption

 The first leg enters through its actual summable
lattice values. Its absolutely convergent continuous Fourier series
is paired with the arbitrary finite spectral measures of the other
legs. No Lebesgue-density regularity is imposed on the first measure.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- An absolutely summable lattice field has a continuous Fourier
series, uniformly bounded by its L1 mass. -/
theorem jetLatticeFourier_continuous (A : ℤ × ℤ → ℂ)
    (hA : Summable (fun x => ‖A x‖)) : Continuous (jetLatticeFourier A) := by
  apply continuous_tsum (fun x => ?_) hA
  · intro x q
    simp [norm_mul]
  · have hc : Continuous (fun q : ℝ × ℝ => renormalizedLatticeCharacter (-q) x) := by
      fun_prop [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
    exact continuous_const.mul hc

/-- The continuous Fourier series is bounded at all momenta by the
same lattice mass, including at the closed low-ball boundary. -/
theorem jetLatticeFourier_norm_le (A : ℤ × ℤ → ℂ)
    (hA : Summable (fun x => ‖A x‖)) (q : ℝ × ℝ) :
    ‖jetLatticeFourier A q‖ ≤ ∑' x : ℤ × ℤ, ‖A x‖ := by
  have hs : Summable (fun x => ‖A x * renormalizedLatticeCharacter (-q) x‖) := by
    simpa [norm_mul] using hA
  simpa only [jetLatticeFourier, norm_mul, renormalizedLatticeCharacter_norm, mul_one] using
    norm_tsum_le_tsum_norm hs

/-- Freely summed anchor paired against an arbitrary joint spectral
measure. Absolute convergence is proved before the interchange. -/
theorem jetFirstFourier_measure_pairing {Ω : Type*} [MeasurableSpace Ω]
    (A : ℤ × ℤ → ℂ) (hA : Summable (fun x => ‖A x‖))
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ) :
    HasSum (fun b : ℤ × ℤ => A b *
      ∫ q, renormalizedLatticeCharacter (Q q) b * g q ∂μ)
      (∫ q, jetLatticeFourier A (-Q q) * g q ∂μ) := by
  have hE (b : ℤ × ℤ) : Measurable (fun q => renormalizedLatticeCharacter (Q q) b) := by
    have hc : Continuous (fun q : ℝ × ℝ => renormalizedLatticeCharacter q b) := by
      fun_prop [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
    exact hc.measurable.comp hQ
  have hs (q : Ω) : Summable (fun b => A b * renormalizedLatticeCharacter (Q q) b) := by
    apply Summable.of_norm
    simpa only [norm_mul, renormalizedLatticeCharacter_norm, mul_one] using hA
  have hh := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun b q => A b * (renormalizedLatticeCharacter (Q q) b * g q))
    (f := fun q => jetLatticeFourier A (-Q q) * g q)
    (fun b q => ‖A b‖ * ‖g q‖)
    (fun b => ((hE b).aestronglyMeasurable.mul hg.aestronglyMeasurable).const_mul _)
    (fun b => Filter.Eventually.of_forall fun q => by simp [norm_mul])
    (Filter.Eventually.of_forall fun q => hA.mul_right ‖g q‖)
    (by simpa only [tsum_mul_right] using hg.norm.const_mul (∑' b, ‖A b‖))
    (Filter.Eventually.of_forall fun q => by
      simpa only [jetLatticeFourier, neg_neg, mul_assoc] using (hs q).hasSum.mul_right (g q))
  simpa only [integral_const_mul] using hh

/-- The first Fourier series times any integrable spectral density
is integrable, with the same uniform lattice-mass bound. -/
theorem jetLatticeFourier_integrable_mul {Ω : Type*} [MeasurableSpace Ω]
    (A : ℤ × ℤ → ℂ) (hA : Summable (fun x => ‖A x‖))
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ) :
    Integrable (fun q => jetLatticeFourier A (Q q) * g q) μ := by
  apply (hg.norm.const_mul (∑' x : ℤ × ℤ, ‖A x‖)).mono'
    (((jetLatticeFourier_continuous A hA).measurable.comp hQ).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
  filter_upwards with q
  change ‖jetLatticeFourier A (Q q) * g q‖ ≤ (∑' x : ℤ × ℤ, ‖A x‖) * ‖g q‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (jetLatticeFourier_norm_le A hA _) (norm_nonneg _)

end TiltedIsing.Impl.RG
