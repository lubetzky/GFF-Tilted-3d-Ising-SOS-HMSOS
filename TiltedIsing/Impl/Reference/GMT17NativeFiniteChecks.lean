-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFiniteTrajectory
import TiltedIsing.Impl.Reference.GMT17NativeFourierJet
import Mathlib.Tactic

/-! # Checks on the actual finite shell multiplier and readouts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

private theorem topFactor_one {x : ℝ} (hx : |x| ≤ Real.pi / 3) : topFactor x = 1 := by
  have habs : topFactor |x| = topFactor x := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, topFactor_even]
  rw [← habs]
  apply (GMT17NativeShell.theta_one_iff GMT17NativeShell.width_pos
    GMT17NativeShell.width_le_half_pi (abs_nonneg x)).mpr
  unfold GMT17NativeShell.width
  linarith

/-- The cutoff nesting needed to derive (6.45) from (6.44), including
the product top, on the centered Brillouin cell. -/
theorem cutoff_mul_succ (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| ≤ Real.pi) (h₂ : |p.2| ≤ Real.pi) :
    cutoff j p * cutoff (j + 1) p = cutoff (j + 1) p := by
  have hπ : Real.pi < 7 * Real.pi / 6 := by linarith [Real.pi_pos]
  rw [cutoff_eq_cutoffLift _ (h₁.trans_lt hπ) (h₂.trans_lt hπ),
    cutoff_eq_cutoffLift _ (h₁.trans_lt hπ) (h₂.trans_lt hπ)]
  cases j with
  | succ j => exact GMT17NativeShell.cutoff_mul_next (j + 1) p
  | zero =>
    change topLift p * GMT17NativeShell.cutoff 1 p = GMT17NativeShell.cutoff 1 p
    by_cases h : TiltedIsing.Impl.RG.momentumNorm p ≤ Real.pi / 3
    · obtain ⟨h₁, h₂⟩ := coord_le_momentumNorm p
      simp [topLift, topFactor_one (h₁.trans h), topFactor_one (h₂.trans h)]
    · have hz : GMT17NativeShell.cutoff 1 p = 0 := by
        unfold GMT17NativeShell.cutoff
        apply GMT17NativeShell.theta_zero GMT17NativeShell.width_pos
          GMT17NativeShell.width_le_half_pi
        rw [pow_one, GMT17NativeShell.width]
        linarith [lt_of_not_ge h]
      simp [hz]

/-- The normalized shell is the difference of the dressed incoming slow
cutoff and the undressed outgoing slow cutoff, as in (6.44). -/
theorem dressedShell_eq_sub_of_ne (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| ≤ Real.pi) (h₂ : |p.2| ≤ Real.pi) {z : ℂ}
    (hz : 1 + z * (cutoff j p : ℂ) ≠ 0) :
    dressedShell j z p =
      (cutoff j p : ℂ) * (1 + z) / (1 + z * (cutoff j p : ℂ)) - cutoff (j + 1) p := by
  have hn : (cutoff j p : ℂ) * (cutoff (j + 1) p : ℂ) = cutoff (j + 1) p := by
    exact_mod_cast cutoff_mul_succ j h₁ h₂
  rw [dressedShell, shell, Complex.ofReal_sub]
  apply (eq_sub_iff_add_eq).2
  apply (div_add' _ _ _ hz).trans ?_
  congr 1
  linear_combination z * hn

/-- The moment used for the generated `z_h` on the actual coefficient
array. At the first Fermi point both the Fourier character and the
kinetic factor `−i` simplify. -/
theorem ratio_eq_firstMoment (n : ℕ) (V : Alg (pairCount n)) :
    ratio n V = ∑ r ∈ relativePositions n,
      liftWeight n r * (r.1 : ℂ) * rootedQuadratic n V 0 r := by
  rw [ratio, kineticA_eq_moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hphase : positionCharacter (fermiPoint 0) r = 1 := by
    simp [fermiPoint, positionCharacter]
  rw [hphase]
  calc
    _ = -(Complex.I * Complex.I) *
        (liftWeight n r * (r.1 : ℂ) * rootedQuadratic n V 0 r) := by
          ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- Subtraction of the local term and field rescaling are both trivial
at the bare step, by the actual quadratic coefficients of the input. -/
theorem first_shellIntegral_bare (n : ℕ) (v : ℝ) :
    shellIntegral n 0 (barePotential n v) =
      majoranaPartialWick n (finiteCovariance n 0 0)
        (TwoBlock.expTrunc (TwoBlock.substitute (barePotential n v))) := by
  rw [shellIntegral, preparedPotential, ratio_bare, kineticPotential_bare, sub_zero,
    add_zero, inv_one]
  congr 2
  have h : TwoBlock.rescaleEven (m := pairCount n) 1 = LinearMap.id := by
    apply (TwoBlock.basis (pairCount n)).ext
    intro S
    simp [TwoBlock.rescaleEven]
  rw [h, LinearMap.id_apply]

end TiltedIsing.Impl.Reference.GMT17Native
