-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingQuotientMass
import all TiltedIsing.Impl.RG.CoefficientRgSampledExteriorFourier
import all TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import TiltedIsing.Impl.RG.DressedDispersionShellFamily
import Mathlib.Tactic

/-! # Twisted sampling of the absorbed correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge
open scoped ContDiff

private theorem centeredLocal_inverse_eq
    (g : ℝ × ℝ → ℂ) {R : ℝ} (hR : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → g q = 0) (x : ℤ × ℤ) :
    normalizedFourierInverse (fun k => g (physicalTorusChartDifference k 0)) x =
      shellInverseFourierInterpolation g (x.1, x.2) := by
  classical
  unfold normalizedFourierInverse shellInverseFourierInterpolation
  congr 1
  apply integral_congr_ae
  have hae : momentumSquare =ᵐ[volume.prod volume] interior momentumSquare := by
    rw [momentumSquare, interior_prod_eq, interior_Icc]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  filter_upwards [hae] with k hk
  dsimp only [momentumPairing]
  by_cases h : k ∈ momentumSquare
  · have hi : k ∈ Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      simpa only [momentumSquare, interior_prod_eq, interior_Icc] using hk.mp h
    have hc := physicalTorusChartDifference_add_interior_shell (0 : ℝ × ℝ) k
      hi.1.1 hi.1.2 hi.2.1 hi.2.2
    rw [zero_add] at hc
    simp only [if_pos h, hc]
  · have hn : R < momentumNorm k := by
      by_contra! h'
      apply h
      change (-Real.pi ≤ k.1 ∧ k.1 ≤ Real.pi) ∧ (-Real.pi ≤ k.2 ∧ k.2 ≤ Real.pi)
      have hi := (abs_fst_le_momentumNorm_period k).trans h'
      have hj := (abs_snd_le_momentumNorm_period k).trans h'
      exact ⟨abs_le.mp (hi.trans hR.le), abs_le.mp (hj.trans hR.le)⟩
    simp [h, hzero k hn]

/-- The local correction sampled around a moving zero uses the Fourier
phase at that same zero. Both the inverse and forward transforms use
the source momentum pairing and its original lattice units. -/
theorem physicalTorusUVLocalCorrection_latticeFourier_of_decay
    (g : ℝ × ℝ → ℂ) (hg : Continuous g) {R : ℝ} (hR : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → g q = 0)
    (habs : Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖))
    (p k : ℝ × ℝ) :
    (∑' x : HexCoord,
      (Complex.exp (Complex.I * (momentumPairing p (x.1,x.2) : ℂ)) *
        shellInverseFourierInterpolation g (x.1,x.2)) *
      Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))) =
      g (physicalTorusChartDifference k p) := by
  have hper (q : ℝ × ℝ) (a b : ℤ) :
      g (physicalTorusChartDifference (q + (2 * Real.pi * (a : ℝ), 2 * Real.pi * (b : ℝ))) 0) =
        g (physicalTorusChartDifference q 0) := by
    rw [physicalTorusChartDifference_addPeriod]
  have hs : Summable (fun x => ‖normalizedFourierInverse
      (fun q => g (physicalTorusChartDifference q 0)) x‖) := by
    simpa only [centeredLocal_inverse_eq g hR hzero] using habs
  have hchart : physicalTorusChartDifference k p = physicalTorusChartDifference (k-p) 0 := by
    simp [physicalTorusChartDifference]
  rw [hchart, ← centeredSymbol_latticeFourier_of_summable g hg hper hs (k-p)]
  apply tsum_congr
  intro x
  rw [centeredLocal_inverse_eq g hR hzero]
  rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [momentumPairing, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

end TiltedIsing.Impl.RG.Packet3

