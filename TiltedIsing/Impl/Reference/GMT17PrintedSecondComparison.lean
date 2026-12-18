-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFoldedSum
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalChecks
public import TiltedIsing.Impl.Reference.GMT17NativeChartCalibratedSecond
public import TiltedIsing.Impl.Reference.GMT17NativeChartCellItem3
import Mathlib.Tactic

/-! # Physical-site comparison of the calibrated and printed second readouts -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The two printed jets give the increment with the independently
measured native divisor. Its physical-site value in doubled fields
is one fourth of the increment in the printed units. -/
theorem printedSecondIncrement_eq_div_four (w : ℕ → ℝ) (ell z : ℝ)
    (hw : w 2 = ell / (1 + z)^2) :
    quarticIncrement (ell : ℂ) z (w 1 : ℂ) / 4 =
      ((w 2 : ℂ) - (w 1 : ℂ)) / 4 := by
  have he : (w 2 : ℂ) = (ell : ℂ) / (1 + (z : ℂ))^2 := by exact_mod_cast hw
  rw [quarticIncrement, ← he]

/-- Reduction of the fixed-depth rate to the two signed readout
estimates. Here `rho` is the independently computed Taylor scalar.
The calibrated chart step supplies the raw quartic. Its full measured
slope is available separately from the Taylor scalar. Both outgoing
divisors in the comparison are the ratios of the respective flows. -/
theorem chartCalibratedSecond_comparison_of_raw_bounds (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) (w : ℕ → ℝ)
    (ell z : ℝ) (rho : ℂ) {η A Q M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hw : w 2 = ell / (1 + z)^2)
    (hu : (h (Fin.last 1)).1.2.2 = (w 1 : ℂ) / 2)
    (hρ : ‖rho‖ ≤ 1 / 2) (hz : ‖(z : ℂ)‖ ≤ 1 / 2)
    (hRatio : ‖rho - (z : ℂ)‖ ≤ A * η)
    (hMass : ‖(ell : ℂ) / 4‖ ≤ M * η) :
    let C := chartTwoStartUnitCandidate D
    let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
    ‖L / 2 - (ell : ℂ) / 4‖ ≤ Q * η^2 →
    ‖rho - (z : ℂ)‖ ≤ (Real.sqrt 2 * A) * η * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    ‖quarticIncrement L rho (h (Fin.last 1)).1.2.2 / 2 -
        ((w 2 : ℂ) - (w 1 : ℂ)) / 4‖ ≤
      (Real.sqrt 2 * (4 * Q + 16 * M * A)) * η^2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro C L hQuartic
  have hb := chartQuarticIncrement_density_sub_le_of_outgoingRatios L (ell : ℂ) rho z
    (w 1 : ℂ) hρ hz
  rw [printedSecondIncrement_eq_div_four w ell z hw, ← hu] at hb
  have hprod : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow,
      mul_inv_cancel₀ (by positivity)]
  constructor
  · calc
      _ ≤ A * η := hRatio
      _ = _ := by linear_combination -(A * η) * hprod
  · calc
      _ ≤ 4 * (Q * η^2) + 16 * (M * η) * (A * η) := by
        exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hQuartic (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_left hMass (by norm_num)) hRatio
            (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hM hη))))
      _ = _ := by linear_combination -((4 * Q + 16 * M * A) * η^2) * hprod

/-- The displacement phase of the printed two-site reinsertion gives
a one-power bound on the conserving support, and zero error in the
raw constant quartic. -/
theorem printedQuartic_twoStarts_sub_centered_norm_le (w : ℝ) (q : Fin 4 → Momentum)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    ‖printedQuarticStart w 0 q + printedQuarticStart w e₁ q -
        (jetLocalQuartic chartCellFermi ((w : ℂ) / 2)).symbol 3 id q‖ ≤
      ‖(w : ℂ) / 2‖ * (|(chartCellMomentum (q 1)).1| + |(chartCellMomentum (q 3)).1|) := by
  rw [printedQuartic_twoStarts_sub_centered w q hq, norm_mul, mul_comm _ Complex.I]
  exact mul_le_mul_of_nonneg_left
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (abs_add_le _ _)) (norm_nonneg _)

end TiltedIsing.Impl.Reference.GMT17Printed
