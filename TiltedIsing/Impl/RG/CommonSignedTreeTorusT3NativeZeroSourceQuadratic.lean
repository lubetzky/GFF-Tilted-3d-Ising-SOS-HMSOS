-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalMultiplier
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import TiltedIsing.Impl.RG.RunningCurvatureComplexHistory
import all TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
import Mathlib.Tactic

/-! # Bare quadratic correction at the native T3 stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Transfer

/-- On the native terminal plateau the one incoming field division puts
the curvature in the cumulative field units of the stop (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The denominator here is the actual old-unit Taylor denominator evaluated
at the selected momentum. -/
theorem physicalT3_nativeBareQuadratic_eq_of_plateau
    (A : AdaptedInfraredCutoffData) (J : ℕ) (hJ : 0 < J)
    (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) (N : ℂ)
    (hζ : 1 + z J ≠ 0) (hcut : nativeAdaptedInfraredCutoff A J q = 1) :
    let L := linearDispersion A.shell w q
    let Z := criticalComplexCumulativeNormalization z J
    N * (physicalItem4OldDenominator A J z w q / (1 + z J)) =
      N * (L + (localDispersion A.shell w q - L) / Z) := by
  intro L Z
  have hZ : Z = criticalComplexCumulativeNormalization z (J-1) * (1+z J) := by
    cases J with
    | zero => omega
    | succ j => rfl
  unfold physicalItem4OldDenominator
  rw [hcut, Complex.ofReal_one, mul_one, hZ, add_div, div_div]
  rw [mul_comm (1 + z J), mul_div_cancel_right₀ _ hζ]

/-- The cumulative complex field factor on the prescribed native history
has the square-root inverse reserve at any regular stop. The lower
bound on `N s_J` pays for the dyadic product (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeInverseWaveFunction_le_of_ratios
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (J : ℕ) (N lo : ℝ)
    (hN : 1 ≤ N) (hlo : 0 < lo) (hstop : lo ≤ N * infraredScale A.shell J)
    (hz : ∀ k, ‖z k‖ ≤ 1 / 4) :
    let Z := criticalComplexCumulativeNormalization z J
    ‖Z⁻¹ - 1‖ ≤ (Real.sqrt (A.shell.dStar.val / lo) + 1) * N ^ (1 / 2 : ℝ) := by
  intro Z
  obtain ⟨_, hRatio⟩ := criticalComplexPreviousNormalization_ratios z
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hz
  let W j := criticalComplexCumulativeNormalization z j
  have hw j : ‖W (j+1) / W j - 1‖ ≤ 1 / 4 := by
    simpa only [W, Nat.add_sub_cancel] using hRatio (j+1)
  obtain ⟨hZpos, hZlow⟩ := runningNormalization_lower_bound (by norm_num : (1/4 : ℝ) < 1)
    (Z := fun j => ‖W j‖) (by simp [W, criticalComplexCumulativeNormalization])
    (runningNormalization_norm_ratio_bound hw) J
  have hLow : (3 / 4 : ℝ) ^ J ≤ ‖Z‖ := by
    norm_num at hZlow ⊢
    exact hZlow
  have hPow : (2 : ℝ)^J ≤ (A.shell.dStar.val / lo) * N := by
    have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^J)).mp
      (show lo ≤ (N * A.shell.dStar.val) / (2 : ℝ)^J by
        simpa only [infraredScale, mul_div_assoc] using hstop)
    calc
      _ ≤ (N * A.shell.dStar.val) / lo := (le_div_iff₀ hlo).mpr (by rwa [mul_comm])
      _ = _ := by rw [mul_div_assoc, mul_comm]
  have hSqrt (j : ℕ) : (Real.sqrt 2)^j = Real.sqrt ((2 : ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ, ih, Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)^j)]
  have hInv : ‖Z⁻¹‖ ≤ Real.sqrt ((2 : ℝ)^J) := by
    rw [norm_inv]
    calc
      _ ≤ ((3 / 4 : ℝ)^J)⁻¹ := (inv_le_inv₀ hZpos (by positivity)).mpr hLow
      _ = (4 / 3 : ℝ)^J := by rw [← inv_pow]; norm_num
      _ ≤ (Real.sqrt 2)^J := pow_le_pow_left₀ (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num : (4 / 3 : ℝ)^2 ≤ 2)) J
      _ = _ := hSqrt J
  have hOne : 1 ≤ Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  calc
    _ ≤ ‖Z⁻¹‖ + 1 := by simpa only [norm_one] using norm_sub_le Z⁻¹ (1 : ℂ)
    _ ≤ Real.sqrt ((A.shell.dStar.val / lo) * N) + Real.sqrt N :=
      add_le_add (hInv.trans (Real.sqrt_le_sqrt hPow)) hOne
    _ = _ := by
      rw [Real.sqrt_mul' _ (by linarith : 0 ≤ N), ← add_one_mul, Real.sqrt_eq_rpow N]

/-- The phase-sensitive determinant comparison uses the difference from
the full scaled dispersion on precisely the same retained mode. The
bare native quadratic contributes an error of order `N⁻¹ᐟ²`, even
when the full dispersion vanishes at that mode (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeBareQuadratic_sub_dispersion_le_of_plateau
    (A : AdaptedInfraredCutoffData) (J : ℕ) (hJ : 0 < J)
    (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) (N lo B K : ℝ)
    (hN : 1 ≤ N) (hlo : 0 < lo) (hstop : lo ≤ N * infraredScale A.shell J)
    (hz : ∀ k, ‖z k‖ ≤ 1 / 4)
    (hcut : nativeAdaptedInfraredCutoff A J q = 1) (hK : 0 ≤ K)
    (hq : ‖q‖ ≤ B / N)
    (hTaylor : ‖localDispersion A.shell w q - linearDispersion A.shell w q‖ ≤ K * ‖q‖^2) :
    ‖(N : ℂ) * (physicalItem4OldDenominator A J z w q / (1 + z J)) -
      (N : ℂ) * localDispersion A.shell w q‖ ≤
      K * B^2 * (Real.sqrt (A.shell.dStar.val / lo) + 1) * N ^ (-1 / 2 : ℝ) := by
  have hζ : 1 + z J ≠ 0 := by
    intro he
    have h := hz J
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
    norm_num at h
  let Z := criticalComplexCumulativeNormalization z J
  let L := linearDispersion A.shell w q
  let R := localDispersion A.shell w q - L
  rw [physicalT3_nativeBareQuadratic_eq_of_plateau A J hJ z w q (N : ℂ) hζ hcut]
  change ‖(N : ℂ) * (L + R / Z) - (N : ℂ) * localDispersion A.shell w q‖ ≤ _
  rw [show (N : ℂ) * (L + R / Z) - (N : ℂ) * localDispersion A.shell w q =
    (N : ℂ) * (R * (Z⁻¹ - 1)) by simp only [R, div_eq_mul_inv]; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hN)]
  simpa only [show -(1 - (1 / 2 : ℝ)) = -1 / 2 by norm_num] using
    scaledRemainder_bound (zero_lt_one.trans_le hN) (norm_nonneg q) hK hq hTaylor
      (physicalT3_nativeInverseWaveFunction_le_of_ratios A z J N lo hN hlo hstop hz)

end TiltedIsing.Impl.RG.Packet3
