-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedIntegral
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLineRotation
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Combining the leading displacement tables

The signed normalization correction is twice the horizontal kinetic
coefficient. The quartic coefficient contains the single sextic
contour and the two-cross table with its factor (1/2!). The single
cross contribution sums to zero.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory

private noncomputable def topMixedPlaneIntegrand (p : ℝ × ℝ) : ℝ :=
  shellLift 0 p * (Real.sin p.1 ^ 2 * Real.sin p.2 ^ 2) /
    (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2)

private theorem topShellLift_continuous : Continuous (shellLift 0) :=
  ((cutoffLift_gevrey 0).1.continuous.sub (cutoffLift_gevrey 1).1.continuous)

private theorem topMixedPlaneIntegrand_integrable : Integrable topMixedPlaneIntegrand := by
  have hc : Continuous topMixedPlaneIntegrand := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hz : Real.sin p.1 = 0 ∧ Real.sin p.2 = 0
    · have hconst : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) p := continuousAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [topShellLift_eventually_zero_of_sine_zero p hz] with q hq
      simp [topMixedPlaneIntegrand, show shellLift 0 q = 0 from hq]
    · have hd : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 ≠ 0 := by
        intro h
        exact hz ⟨by nlinarith [sq_nonneg (Real.sin p.2)],
          by nlinarith [sq_nonneg (Real.sin p.1)]⟩
      unfold topMixedPlaneIntegrand
      have hf := topShellLift_continuous
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  apply hc.integrable_of_hasCompactSupport
  exact topShellLift_hasCompactSupport.mono fun p hp hz => hp (by simp [topMixedPlaneIntegrand, hz])

private noncomputable def topPairedPlaneIntegrand (p : ℝ × ℝ) : ℝ :=
  planeTopPairedMomentumWeight p * (1 - topInnerAlias p) * shellLift 0 p

private theorem topInnerAlias_swap (p : ℝ × ℝ) : topInnerAlias p.swap = topInnerAlias p := by
  have h (x : ℝ × ℝ) : cutoffLift 1 x.swap = cutoffLift 1 x := by
    simp [cutoffLift, GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm, add_comm]
  simp only [topInnerAlias, Prod.fst_swap, Prod.snd_swap]
  have h₀ : cutoffLift 1 (|p.2|, |p.1|) = cutoffLift 1 (|p.1|, |p.2|) :=
    h (|p.1|, |p.2|)
  have h₁ : cutoffLift 1 (Real.pi - |p.2|, |p.1|) =
      cutoffLift 1 (|p.1|, Real.pi - |p.2|) :=
    h (|p.1|, Real.pi - |p.2|)
  have h₂ : cutoffLift 1 (|p.2|, Real.pi - |p.1|) =
      cutoffLift 1 (Real.pi - |p.1|, |p.2|) :=
    h (Real.pi - |p.1|, |p.2|)
  have h₃ : cutoffLift 1 (Real.pi - |p.2|, Real.pi - |p.1|) =
      cutoffLift 1 (Real.pi - |p.1|, Real.pi - |p.2|) :=
    h (Real.pi - |p.1|, Real.pi - |p.2|)
  rw [h₀, h₁, h₂, h₃]
  ring

private theorem topIncrementDensity_eq_integrands (p : ℝ × ℝ) :
    planeTopIncrementDensity p =
      shellLift 0 p - topMixedPlaneIntegrand p -
        (topPairedPlaneIntegrand p + topPairedPlaneIntegrand p.swap) := by
  rw [planeTopIncrementDensity_eq_signed]
  dsimp only [topMixedPlaneIntegrand, topPairedPlaneIntegrand]
  rw [topShellLift_swap, topInnerAlias_swap]
  simp only [planeTopPairedMomentumWeight, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (Real.sin p.2 ^ 2) (Real.sin p.1 ^ 2)]
  simp only [div_eq_mul_inv]
  ring

private theorem topIncrementIntegral_eq_integrals :
    planeTopIncrementIntegral =
      ((2 * Real.pi) ^ 2)⁻¹ *
        ((∫ p : ℝ × ℝ, shellLift 0 p) / 4 -
          (∫ p, topMixedPlaneIntegrand p) / 4 - (∫ p, topPairedPlaneIntegrand p) / 2) := by
  let F := shellLift 0
  let M := topMixedPlaneIntegrand
  let P := topPairedPlaneIntegrand
  have hf : Integrable F := topShellLift_continuous.integrable_of_hasCompactSupport
    topShellLift_hasCompactSupport
  have hm : Integrable M := topMixedPlaneIntegrand_integrable
  have hp : Integrable P := topPairedPlaneIntegrand_integrable
  have hps : Integrable (fun p : ℝ × ℝ => P p.swap) := hp.swap
  have hswap : (∫ p : ℝ × ℝ, P p.swap) = ∫ p : ℝ × ℝ, P p :=
    integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) P
  rw [planeTopIncrementIntegral]
  simp_rw [topIncrementDensity_eq_integrands]
  change ((∫ p : ℝ × ℝ, F p - M p - (P p + P p.swap)) / (4 * (2 * Real.pi) ^ 2)) = _
  have hfm : Integrable (fun p => F p - M p) := hf.sub hm
  have hpp : Integrable (fun p => P p + P p.swap) := hp.add hps
  rw [integral_sub hfm hpp, integral_sub hf hm, integral_add hp hps, hswap]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The signed combination of the kinetic, sextic, and two-cross
tables is the positive top-shell increment integral. This evaluates
the tables independently of the reindexing from the rooted Wick data. -/
theorem topSignedTables_eq_incrementIntegral :
    let K := (-1 / 16 : ℂ) * (topKineticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum
    let X := (1 / 32 ^ 2 : ℂ) *
      ((topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum +
        (-(Complex.I ^ 3)) * (topSexticSignTable.map (fun dc =>
          (dc.2 : ℂ) * planeTopPhysicalLine dc.1.swap)).sum)
    let P := (1 / (2 * 16 ^ 2) : ℂ) * (topPairedSignTable.map (fun dc =>
      (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum
    X + P - 2 * K = (planeTopIncrementIntegral : ℂ) := by
  dsimp only
  rw [topKineticSignTable_integral, topSexticSignTable_total_integral,
    topPairedSignTable_eq_planeIntegral, topIncrementIntegral_eq_integrals]
  have hM :
      (fun p : ℝ × ℝ => (shellLift 0 p : ℂ) *
        ((Real.sin p.1 : ℂ) ^ 2 * (Real.sin p.2 : ℂ) ^ 2) /
          ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2)) =
      fun p => (topMixedPlaneIntegrand p : ℂ) := by
    funext p
    simp only [topMixedPlaneIntegrand, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_pow]
  rw [hM, integral_complex_ofReal, integral_complex_ofReal]
  change (-1 / 4 : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * (↑(∫ p, topMixedPlaneIntegrand p)) +
    ↑((-1 / 2 : ℝ) * ((2 * Real.pi) ^ 2)⁻¹ * ∫ p, topPairedPlaneIntegrand p) -
    2 * ((-1 / 8 : ℂ) * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ↑(∫ p : ℝ × ℝ, shellLift 0 p))) = _
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT17Native
