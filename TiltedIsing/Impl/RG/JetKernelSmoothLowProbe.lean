-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSmoothLowDensity
import Mathlib.Tactic

/-! # Summable low probes with nonzero Fourier value

Reconstruction at an interior momentum. Smoothness
and compact support provide all lattice jet summability, while Fourier
reconstruction makes the prescribed interior value exactly one.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- All actual jets of a smooth low density are lattice summable. -/
theorem JetLowFunction.ofSmoothDensity_jet_summable
    (R : ℝ) (α : Fin 4) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ k, R < momentumNorm k → f k = 0)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (m : JetMultiIndex) :
    Summable (fun b : ℤ × ℤ => ‖((ofSmoothDensity R α f hf).jet m).latticeValue b‖) := by
  have hh := jetSmoothKernel_lattice_summable
    (fun k => f k * jetDerivativePolynomial m k)
    (hf.mul (jetDerivativePolynomial_contDiff m)) (by
      intro x hx
      change infraredUnitChart f x * _ = 0
      rw [hz x hx, zero_mul])
  convert hh using 1
  funext b
  rw [JetLowFunction.latticeValue, ofSmoothDensity_jet_value R α f hf hsupp]
  rfl

/-- The zeroth polynomial is exactly one. -/
@[simp] theorem jetDerivativePolynomial_zero (k : ℝ × ℝ) :
    jetDerivativePolynomial JetMultiIndex.zero k = 1 := by
  simp [jetDerivativePolynomial, JetMultiIndex.zero]

/-- The actual zeroth jet has the original values. -/
@[simp] theorem JetLowFunction.jet_zero_latticeValue {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) : (φ.jet JetMultiIndex.zero).latticeValue = φ.latticeValue := rfl

/-- Reconstruction of the Fourier series of the actual low probe. -/
theorem JetLowFunction.ofSmoothDensity_latticeFourier
    (R : ℝ) (α : Fin 4) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ k, R < momentumNorm k → f k = 0)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (k : ℝ × ℝ) (hk : ‖k‖ ≤ Real.pi) :
    jetLatticeFourier (ofSmoothDensity R α f hf).latticeValue k = f k := by
  have he : (ofSmoothDensity R α f hf).latticeValue =
      fun b => shellInverseFourierInterpolation f (rgIntegerDisplacement b) := by
    funext b
    have hh := ofSmoothDensity_jet_value R α f hf hsupp JetMultiIndex.zero
      (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ)
    simp only [jetDerivativePolynomial_zero, mul_one] at hh
    simpa [JetLowFunction.jet, JetMultiIndex.zero, JetLowFunction.iteratedDirectional,
      JetLowFunction.latticeValue, jetDerivativePolynomial_zero, rgIntegerDisplacement] using hh
  rw [he]
  exact jetSmoothKernel_latticeFourier f hf hz k hk

/-- At every strictly interior momentum there is an actual low field
whose Fourier series is one there and whose every jet is summable. -/
theorem jetLow_summable_probe {R : ℝ} (hR : 0 < R) (hRπ : R < Real.pi)
    (α : Fin 4) (k : ℝ × ℝ) (hk : momentumNorm k < R) (hkπ : ‖k‖ ≤ Real.pi) :
    ∃ φ : JetLowFunction R α,
      (∀ m : JetMultiIndex, Summable (fun b : ℤ × ℤ => ‖(φ.jet m).latticeValue b‖)) ∧
      jetLatticeFourier φ.latticeValue k = 1 := by
  obtain ⟨r, hkr, hr⟩ := exists_between (max_lt hk hR)
  obtain ⟨u, hru, hu⟩ := exists_between hr
  have hrpos : 0 < r := (le_max_right _ _).trans_lt hkr
  obtain ⟨f, hf, hz, hone, hzero⟩ := jetLow_smoothCutoff r u hrpos hru (hu.trans hRπ)
  have hsupp : ∀ q, R < momentumNorm q → f q = 0 :=
    fun q hq => hzero q (hu.le.trans hq.le)
  refine ⟨JetLowFunction.ofSmoothDensity R α f hf,
    JetLowFunction.ofSmoothDensity_jet_summable R α f hf hsupp hz, ?_⟩
  rw [JetLowFunction.ofSmoothDensity_latticeFourier R α f hf hsupp hz k hkπ]
  exact hone k ((le_max_left _ _).trans hkr.le)

end TiltedIsing.Impl.RG
