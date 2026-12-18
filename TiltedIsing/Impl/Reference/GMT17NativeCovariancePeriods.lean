-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Antiperiodic seam reduction of covariance rows in (6.43) -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

private theorem positionCharacter_add (p : ℝ × ℝ) (x y : Position) :
    positionCharacter p (x + y) = positionCharacter p x * positionCharacter p y := by
  unfold positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem exp_pi_parity (k : ℤ) :
    Complex.exp (((Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      if k % 2 = 0 then 1 else -1 := by
  have h : k % 2 + 2 * (k / 2) = k := Int.emod_add_mul_ediv k 2
  have he : (((Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k / 2 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (k % 2 : ℤ) * ((Real.pi : ℂ) * Complex.I) := by
    have hc : ((k % 2 : ℤ) : ℂ) + 2 * ((k / 2 : ℤ) : ℂ) = (k : ℂ) := by
      exact_mod_cast h
    push_cast
    rw [← hc]
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  split_ifs with hk
  · simp [hk]
  · norm_num [show k % 2 = 1 by omega, Complex.exp_pi_mul_I]

/-- The half-shifted grid character acquires exactly the spin sign across
the full periods of (11), independent of the index. -/
theorem positionCharacter_finiteMode_period (n : ℕ) (a : Site n) (q : Position) :
    positionCharacter (finiteModeMomentum a) (periodDisplacement n q) = windingSign q := by
  let k : ℤ := (2 * (a.1.val : ℤ) + 1 - side n) * q.1 +
    (2 * (a.2.val : ℤ) + 1 - side n) * q.2
  have hL : (side n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (side n)
  have hangle :
      (finiteModeMomentum a).1 * ((periodDisplacement n q).1 : ℝ) +
        (finiteModeMomentum a).2 * ((periodDisplacement n q).2 : ℝ) =
      Real.pi * (k : ℝ) := by
    simp only [finiteModeMomentum, periodDisplacement, k, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    field_simp
  have hpar : k % 2 = (q.1 + q.2) % 2 := by
    dsimp only [k, side]
    simp [Int.add_emod, Int.sub_emod, Int.mul_emod]
  rw [positionCharacter, hangle, exp_pi_parity, hpar, windingSign]

/-- Multiplication by the spin sign transports the first argument of the
site covariance when its lifted position crosses either seam. -/
theorem finiteCovariance_add_period_left (n j : ℕ) (z : ℂ) (a b : Leg) (q : Position) :
    finiteCovariance n j z (a.1 + periodDisplacement n q, a.2) b =
      windingSign q * finiteCovariance n j z a b := by
  by_cases hab : a.2 = b.2
  · simp only [finiteCovariance, ite_eq_left hab, add_sub_right_comm, positionCharacter_add]
    have h (k : Site n) :
        positionCharacter (-finiteModeMomentum k) (periodDisplacement n q) = windingSign q := by
      rw [← finiteModeMomentum_reflect n k, positionCharacter_finiteMode_period]
    simp_rw [h]
    have hf (a b : ℂ) : a * windingSign q * b = windingSign q * (a * b) := by ring
    simp_rw [hf]
    rw [← Finset.mul_sum, mul_left_comm]
  · simp [finiteCovariance, hab]

theorem finiteCovariance_add_period_right (n j : ℕ) (z : ℂ) (a b : Leg) (q : Position) :
    finiteCovariance n j z a (b.1 + periodDisplacement n q, b.2) =
      windingSign q * finiteCovariance n j z a b := by
  rw [finiteCovariance_skew n j z (b.1 + periodDisplacement n q, b.2) a,
    finiteCovariance_add_period_left, finiteCovariance_skew n j z a b, mul_neg, neg_neg]

end TiltedIsing.Impl.Reference.GMT17Native
