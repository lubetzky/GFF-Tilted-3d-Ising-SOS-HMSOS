-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.Reference.NativeInsertion
import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import Mathlib.Tactic

/-! # Exact dilation of the complex absorbed planar shell -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At an equal complex ratio, the entire absorbed position covariance
scales with degree one. This includes the denominator of the dressing. -/
theorem absorbedPlanarShell_succ (P : GMT20Parameters) (c : ℝ) (j : ℕ)
    (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (P.shellMultiplier c (j + 1) z w) x =
      (1 / 2 : ℂ) * shellInverseFourierInterpolation (P.shellMultiplier c j z w) ((1 / 2 : ℝ) • x) := by
  have hs (q : ℝ × ℝ) : (1 / 2 : ℝ) • q = (q.1 / 2, q.2 / 2) := by
    ext <;> simp [div_eq_mul_inv, mul_comm]
  have hmul : (fun q => (((1 / 2 : ℝ) : ℂ) * P.shellMultiplier c (j + 1) z w ((1 / 2 : ℝ) • q))) =
      P.shellMultiplier c j z w := by
    funext q
    have hg : P.shellMultiplier c (j + 1) z w (q.1 / 2, q.2 / 2) =
        2 * P.shellMultiplier c j z w q := shellLine_halve P c j z w q
    rw [hs, hg]
    push_cast
    ring
  have h := shellInverseFourierInterpolation_rescale (P.shellMultiplier c (j + 1) z w) (1 / 2)
    (by norm_num) x
  rw [hmul] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

/-- Any fixed-depth absorbed planar shell can be reduced to the unit
shell at the same ratio. This is the position normalization used for
weighted line estimates and for aligning common shells at fixed lag. -/
theorem absorbedPlanarShell_eq_rescaled (P : GMT20Parameters) (c : ℝ) (j : ℕ)
    (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    let s := ((2 : ℝ) ^ j)⁻¹
    shellInverseFourierInterpolation (P.shellMultiplier c j z w) x =
      (s : ℂ) * shellInverseFourierInterpolation (P.shellMultiplier c 0 z w) (s • x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    dsimp only at ih ⊢
    rw [absorbedPlanarShell_succ, ih, smul_smul, ← mul_assoc]
    have hscale : ((2 : ℝ) ^ (j + 1))⁻¹ = ((2 : ℝ) ^ j)⁻¹ * (1 / 2) := by
      rw [pow_succ, mul_inv_rev, one_div, mul_comm]
    rw [hscale, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      mul_comm (1 / 2 : ℂ)]

end TiltedIsing.Impl.Reference.Packet7R1
