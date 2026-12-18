-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLatticeConvolution
public import TiltedIsing.Impl.RG.JetKernelSpectralForm
import Mathlib.Tactic

/-!
# Fourier exclusion for summable low functions with arbitrary spectra

 Smooth spectral filters and absolutely summable
lattice convolutions detect the Fourier support of the first low
family without assuming that its spectral measure has a smooth
Lebesgue density.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Actual values of a low function at lattice positions. -/
@[expose] noncomputable def JetLowFunction.latticeValue {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℤ × ℤ) : ℂ :=
  φ.value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ)

/-- Negating both arguments preserves the angular character. -/
theorem jetLatticeCharacter_neg_neg (q : ℝ × ℝ) (x : ℤ × ℤ) :
    renormalizedLatticeCharacter (-q) (-x) = renormalizedLatticeCharacter q x := by
  simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]

/-- A smooth central-chart inverse Fourier kernel has an absolutely
summable unshifted lattice restriction. -/
theorem jetSmoothKernel_lattice_summable (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0) :
    Summable (fun x : ℤ × ℤ => ‖shellInverseFourierInterpolation f (rgIntegerDisplacement x)‖) := by
  apply (Equiv.neg (ℤ × ℤ)).summable_iff.mp
  convert jetDensityLattice_summable f hf hz using 1
  funext x
  simp [jetDensityLattice, rgIntegerDisplacement]

/-- Fourier reconstruction for the actual unshifted lattice kernel,
using the negative angular phase of `jetLatticeFourier`. -/
theorem jetSmoothKernel_latticeFourier (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    jetLatticeFourier (fun x => shellInverseFourierInterpolation f (rgIntegerDisplacement x)) q = f q := by
  have hh : HasSum (fun x : ℤ × ℤ =>
      shellInverseFourierInterpolation f (-(x.1 : ℝ), -(x.2 : ℝ)) *
        Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)))
      (jetDensityPeriodization f q) := by
    apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
    exact jetDensityPeriodization_hasSum f hf hz q
  rw [jetDensityPeriodization_eq f hf hz q hq] at hh
  unfold jetLatticeFourier
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq
    (fun x : ℤ × ℤ => shellInverseFourierInterpolation f (rgIntegerDisplacement x) *
      renormalizedLatticeCharacter (-q) x)]
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro x
  simp only [show (Equiv.neg (ℤ × ℤ)) x = -x from rfl, jetLatticeCharacter_neg_neg]
  simp [rgIntegerDisplacement, renormalizedLatticeCharacter, sourceMomentumDot, momentumPairing]

/-- Any smooth spectral filter that annihilates the first low
function also annihilates its continuous lattice Fourier series.
This includes singular first spectral measures; L1 is required only
of the actual lattice values. -/
theorem JetLowFunction.smoothFilter_mul_latticeFourier_eq_zero
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (hR : R ≤ Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hzero : ∀ᵐ q ∂φ.spectralMeasure, f (jetSignedCoordinates α q) = 0)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    f q * jetLatticeFourier φ.latticeValue q = 0 := by
  let B := fun x : ℤ × ℤ => shellInverseFourierInterpolation f (rgIntegerDisplacement x)
  have he (a : ℤ × ℤ) : (∑' y : ℤ × ℤ, B (a - y) * φ.latticeValue y) = 0 := by
    have hh : HasSum (fun y : ℤ × ℤ =>
        shellInverseFourierInterpolation f
          (((a.1 : ℝ), (a.2 : ℝ)) - rgIntegerDisplacement y) * φ.latticeValue y) 0 := by
      apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
      exact φ.smoothFilter_hasSum_zero_of_ae_zero hR f hf hz hzero
        (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ)
    convert hh.tsum_eq using 1
    apply tsum_congr
    intro y
    congr 1
    simp [B, rgIntegerDisplacement]
  have hh := jetLatticeFourier_convolution φ.latticeValue B hφ
    (jetSmoothKernel_lattice_summable f hf hz) q
  rw [jetSmoothKernel_latticeFourier f hf hz q hq] at hh
  rw [← hh]
  simp only [he, jetLatticeFourier, zero_mul, tsum_zero]

end TiltedIsing.Impl.RG
