-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Spectral displacement bound for the folded inner band

This is the pointwise estimate for the same Fourier phases on both
Gram vectors. A scalar change to old field units preserves the bound.
The weighted sums of displaced Fourier lines require uniform
differentiated estimates in addition to this support calculation.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped InnerProductSpace

/-- The actual folded Fourier phase on its positive-shell support
has a relative displacement radius linear in the engineering scale. -/
theorem chartCellPhase_sub_le_of_active (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z : ℂ) (ω : Fin 2) (α : Fin 4)
    (x y : Position) (q : ℂ)
    (hq : chartCellMultiplier j z ω (q.re, q.im) ≠ 0) :
    ‖jetShellPhase α q (jetShellSite x) - jetShellPhase α q (jetShellSite y)‖ ≤
      (max 1 (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val) * infraredScale D j) *
        ‖jetShellSite x - jetShellSite y‖ := by
  let a : ℝ := jetLabelSign α * inner ℝ q (jetShellSite x)
  let b : ℝ := jetLabelSign α * inner ℝ q (jetShellSite y)
  have hsign : ‖jetLabelSign α‖ = 1 := by
    rw [Real.norm_eq_abs]
    unfold jetLabelSign
    split_ifs <;> norm_num
  have hp : ‖q‖ ≤ max 1 (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val) *
      infraredScale D j := by
    have hnorm : ‖q‖ = momentumNorm (q.re, q.im) := by
      rw [Complex.norm_def, Complex.normSq_apply, momentumNorm]
      simp only [pow_two]
    rw [hnorm]
    exact (chartCellMultiplier_inner_radius_of_ne_zero D hj z ω hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_pos D.dStar.property (by positivity)).le)
  change ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ _
  have hfactor : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * (b : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  change ‖jetLabelSign α * inner ℝ q (jetShellSite x) -
    jetLabelSign α * inner ℝ q (jetShellSite y)‖ ≤ _
  rw [← mul_sub, norm_mul, hsign, one_mul, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end TiltedIsing.Impl.Reference.GMT17Native
