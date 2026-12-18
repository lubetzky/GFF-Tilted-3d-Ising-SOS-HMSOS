-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityCoefficientMoments
import Mathlib.Tactic

/-! # First moments of the actual linear shell sums

The stretched-exponential weighted bounds of `infraredCovarianceNode`
imply the first spatial moments needed in the source.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

theorem diracLatticeNorm_le_momentumNorm (z : ℤ × ℤ) :
    ‖z‖ ≤ momentumNorm ((z.1 : ℝ), (z.2 : ℝ)) := by
  have h := momentumProductNorm_le ((z.1 : ℝ), (z.2 : ℝ))
  simpa only [Prod.norm_def, Int.norm_cast_real] using h

/-- A positive stretched exponential absorbs one spatial factor. -/
theorem diracFirstMomentWeight_le_exp (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (z : ℤ × ℤ) :
    1 + ‖z‖ ≤ (1 + 2 / (a ^ 2 * s)) *
      Real.exp (a * Real.sqrt (s * momentumNorm ((z.1 : ℝ), (z.2 : ℝ)))) := by
  let t := momentumNorm ((z.1 : ℝ), (z.2 : ℝ))
  have ht : 0 ≤ t := momentumNorm_nonneg _
  have he := Real.pow_div_factorial_le_exp (a * Real.sqrt (s * t)) (show 0 ≤ a * Real.sqrt (s * t) by positivity) 2
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.mul_one, Nat.one_mul] at he
  have hsq := Real.sq_sqrt (mul_nonneg hs.le ht)
  have hden : 0 < a ^ 2 * s := by positivity
  have hnum : (a ^ 2 * s) * ‖z‖ ≤ 2 * Real.exp (a * Real.sqrt (s * t)) := by
    have hn := diracLatticeNorm_le_momentumNorm z
    change ‖z‖ ≤ t at hn
    have hprod := mul_le_mul_of_nonneg_left hn hden.le
    nlinarith
  have hnorm : ‖z‖ ≤ 2 / (a ^ 2 * s) * Real.exp (a * Real.sqrt (s * t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith [hnum]
  have hone : 1 ≤ Real.exp (a * Real.sqrt (s * t)) := Real.one_le_exp (by positivity)
  change 1 + ‖z‖ ≤ (1 + 2 / (a ^ 2 * s)) * Real.exp (a * Real.sqrt (s * t))
  nlinarith

theorem diracFirstMoment_summable_of_exp {f : ℤ × ℤ → ℂ}
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hf : Summable (fun z => Real.exp (a * Real.sqrt
      (s * momentumNorm ((z.1 : ℝ), (z.2 : ℝ)))) * ‖f z‖)) :
    Summable (fun z => (1 + ‖z‖) * ‖f z‖) := by
  apply (hf.mul_left (1 + 2 / (a ^ 2 * s))).of_nonneg_of_le (fun z => by positivity)
  intro z
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (diracFirstMomentWeight_le_exp a s ha hs z) (norm_nonneg (f z))

/-- Every actual linear shell has a summable first moment. -/
theorem diracLinearShell_firstMoment_summable (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    Summable (fun z => (1 + ‖z‖) * ‖linearShellCovariance D j flavor z‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := (infraredCovarianceNode D).1 0
  have hw := (hb 0 0 rfl j flavor).2
  dsimp only at hw
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hfull : Summable (fun z : ℤ × ℤ => (1 + ‖z‖) * ‖shellCovariance D j flavor z‖) := by
    apply diracFirstMoment_summable_of_exp (c / 2) (infraredScale D j) (by positivity) hs
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      shellCovarianceInterpolation_at_lattice] using hw.1
  have hrem : Summable (fun z : ℤ × ℤ => (1 + ‖z‖) *
      ‖shellCovariance D j flavor z - linearShellCovariance D j flavor z‖) := by
    apply diracFirstMoment_summable_of_exp (c / 2) (infraredScale D j) (by positivity) hs
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      shellCovarianceRemainderInterpolation, shellCovarianceInterpolation_at_lattice,
      linearShellCovarianceInterpolation_at_lattice] using hw.2.2.1
  apply (hfull.add hrem).of_nonneg_of_le (fun z => by positivity)
  intro z
  have h := norm_sub_le (shellCovariance D j flavor z)
    (shellCovariance D j flavor z - linearShellCovariance D j flavor z)
  have hn : ‖linearShellCovariance D j flavor z‖ ≤ ‖shellCovariance D j flavor z‖ +
      ‖shellCovariance D j flavor z - linearShellCovariance D j flavor z‖ := by
    simpa only [sub_sub_cancel] using h
  calc
    _ ≤ (1 + ‖z‖) * (‖shellCovariance D j flavor z‖ +
        ‖shellCovariance D j flavor z - linearShellCovariance D j flavor z‖) := by gcongr
    _ = _ := by ring

/-- All finite shell sums used by the reference model have the required
first moment, with no additional regularity premise on the source kernel. -/
theorem diracReferencePropagator_firstMoment_summable
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (flavor : Fin 2) :
    Summable (fun z => (1 + ‖z‖) * ‖diracReferencePropagator D J flavor z‖) := by
  change Summable (fun z => (1 + ‖z‖) * ‖∑ j ∈ J flavor,
    linearShellCovariance D j flavor z‖)
  induction J flavor using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have h := diracWeighted_summable_add (fun z : ℤ × ℤ => 1 + ‖z‖)
      (fun z => by positivity) (diracLinearShell_firstMoment_summable D j flavor) ih
    simpa only [Finset.sum_insert hj] using h

end TiltedIsing.Impl.RG
