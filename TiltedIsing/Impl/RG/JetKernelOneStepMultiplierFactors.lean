-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.Tactic

/-!
# Separate the actual Fourier factors of a Wick line

When both occurrences of a Wick line belong to the sliced input
vertex, keep their common momentum as an integration variable.
Each endpoint at fixed momentum is one plane wave with all its jets.
-/

public section
open Classical MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The spectrum of a plane wave evaluates all derivative labels at
the one atom. -/
theorem jetShellPlaneWave_jet (R : ℝ) (α : Fin 4) (q : ℂ) (hq : ‖q‖ ≤ R)
    (m : JetMultiIndex) (x : ℂ) :
    (((JetLowFunction.planeWave R α q hq).jet m).value x) =
      jetShellPhase α q x * jetLegMultiplier α m (q.re, q.im) := by
  let φ := JetLowFunction.planeWave R α q hq
  change (φ.jet m).value x = _
  rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum φ m).1]
  simp_rw [(jetKernelOneStep_jet_spectrum φ m).2]
  change (∫ t, jetShellPhase α t x * (jetLegMultiplier α m (t.re, t.im) * 1)
    ∂Measure.dirac q) = _
  simp

/-- A pair with both positions free is one momentum integral of two
signed plane-wave factors. Restriction to the input ball leaves the
integral unchanged by (G3). -/
theorem jetShellMultiplierJets_eq_integral_legFactors
    (R : ℝ) (f : Fin 2 → ℂ → ℂ) (w : Fin 2)
    (hsupp : ∀ q, f w q ≠ 0 → ‖q‖ ≤ R)
    (m m' : JetMultiIndex) (x y : ℤ × ℤ) :
    jetShellMultiplierJets f m m' w (x - y) =
      ∫ q in Metric.closedBall (0 : ℂ) R,
        (jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
          jetLegMultiplier (jetBlackLabel w) m (q.re, q.im)) *
        (jetShellPhase (jetWhiteLabel w) q (jetShellSite y) *
          jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im)) * f w q := by
  symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold jetShellMultiplierJets
    apply integral_congr_ae
    filter_upwards with q
    rw [← jetShellPhase_black_white w q x y]
    ring
  · intro q hq
    have hz : f w q = 0 := by
      by_contra hn
      exact hq (by simpa using hsupp q hn)
    rw [hz, mul_zero]

/-- In physical momentum coordinates the two derivative multipliers
combine into the ordinary coordinate multiplier and the white-leg sign. -/
theorem jetShell_black_white_derivativeFactor (w : Fin 2) (m m' : JetMultiIndex)
    (q : ℝ × ℝ) :
    jetLegMultiplier (jetBlackLabel w) m q * jetLegMultiplier (jetWhiteLabel w) m' q =
      (-1 : ℂ) ^ m'.order *
        infraredMomentumPower (m.val 0 + m'.val 0) (m.val 1 + m'.val 1) q := by
  fin_cases w <;>
    simp [jetLegMultiplier, jetMomentumCoordinate, jetBlackLabel, jetWhiteLabel,
      jetLabelSign, infraredMomentumPower, JetMultiIndex.order, Fin.prod_univ_two,
      Fin.sum_univ_two, Complex.ofReal_mul, mul_pow, pow_add] <;> ring

/-- The multiplier jets are the source derivatives of the actual
inverse Fourier interpolation. A smooth compactly supported
multiplier has all the moments used for these derivatives. -/
theorem jetShellMultiplierJets_eq_multiPartial
    (F : Fin 2 → ℝ × ℝ → ℂ) (c : ℂ) (w : Fin 2)
    (hf : ContDiff ℝ ∞ (F w)) (hcomp : HasCompactSupport (F w))
    (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    jetShellMultiplierJets (fun v => jetShellInverseDensity c (F v)) m m' w x =
      c * (-1 : ℂ) ^ m'.order *
        shellMultiPartial (shellInverseFourierInterpolation (F w))
          (m.val 0 + m'.val 0, m.val 1 + m'.val 1) (rgIntegerDisplacement x) := by
  unfold jetShellMultiplierJets
  have hx (q : ℂ) :
      jetLabelSign (jetBlackLabel w) * inner ℝ q (jetShellSite x) =
        momentumPairing (q.re, q.im) (rgIntegerDisplacement x) := by
    fin_cases w <;> simp [jetBlackLabel, jetLabelSign, jetShellSite,
      rgIntegerDisplacement, momentumPairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    <;> ring
  simp_rw [jetShell_black_white_derivativeFactor, jetShellInverseDensity, jetShellPhase, hx]
  have hi := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun q : ℝ × ℝ => Complex.exp (Complex.I *
      (momentumPairing q (rgIntegerDisplacement x) : ℂ)) *
      (((-1 : ℂ) ^ m'.order *
        infraredMomentumPower (m.val 0 + m'.val 0) (m.val 1 + m'.val 1) q) *
        (c * (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * F w q)))
  simp only [Complex.measurableEquivRealProd_apply] at hi
  rw [hi, shellInverseFourierInterpolation_multiPartial hf hcomp]
  simp only [shellInverseFourierInterpolation, Complex.real_smul, Complex.ofReal_inv]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  ring

end TiltedIsing.Impl.RG
