-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.RectangleSine
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! # The explicit sine modes are Dirichlet eigenfunctions

Boundary values and the Laplacian identity for the eigenbasis in §6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open Real

namespace TiltedIsing.Impl

private theorem hasDerivAt_sinePhase (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => π * (n + 1) * ((t - a) / (b - a)))
      (π * (n + 1) / (b - a)) x := by
  convert (((hasDerivAt_id x).sub_const a).div_const (b - a)).const_mul
    (π * (n + 1)) using 1 <;> try ring
  funext t
  dsimp
  ring

/-- The first derivative of an interval sine mode. -/
theorem deriv_intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (intervalSineMode a b n) x =
      √(2 / (b - a)) * (π * (n + 1) / (b - a)) *
        cos (π * (n + 1) * ((x - a) / (b - a))) := by
  have hd := ((hasDerivAt_sinePhase a b n x).sin.const_mul √(2 / (b - a))).deriv
  unfold intervalSineMode
  rw [hd]
  ring

/-- The second derivative has the Dirichlet eigenvalue with a minus sign. -/
theorem deriv_deriv_intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (intervalSineMode a b n)) x =
      -(π * (n + 1) / (b - a)) ^ 2 * intervalSineMode a b n x := by
  have heq : deriv (intervalSineMode a b n) = fun t =>
      √(2 / (b - a)) * (π * (n + 1) / (b - a)) *
        cos (π * (n + 1) * ((t - a) / (b - a))) := funext (deriv_intervalSineMode a b n)
  rw [heq]
  have hd := ((hasDerivAt_sinePhase a b n x).cos.const_mul
    (√(2 / (b - a)) * (π * (n + 1) / (b - a)))).deriv
  rw [hd]
  unfold intervalSineMode
  ring

namespace CorrectionRectangle

/-- Both pairs of opposite boundary values vanish. -/
theorem sineMode_boundary (U : CorrectionRectangle) (j : ℕ × ℕ) (x y : ℝ) :
    U.sineMode j (U.lower.1, y) = 0 ∧ U.sineMode j (U.upper.1, y) = 0 ∧
      U.sineMode j (x, U.lower.2) = 0 ∧ U.sineMode j (x, U.upper.2) = 0 := by
  simp only [sineMode, (intervalSineMode_endpoints U.lower.1 U.upper.1 j.1).1,
    (intervalSineMode_endpoints U.lower.1 U.upper.1 j.1).2,
    (intervalSineMode_endpoints U.lower.2 U.upper.2 j.2).1,
    (intervalSineMode_endpoints U.lower.2 U.upper.2 j.2).2, mul_zero, zero_mul,
    and_self]

/-- The classical Dirichlet Laplacian eigenfunction identity for each explicit mode. -/
theorem sineMode_laplacian (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) :
    deriv (deriv (fun t => U.sineMode j (t, x.2))) x.1 +
      deriv (deriv (fun t => U.sineMode j (x.1, t))) x.2 =
        -U.eigenvalue j * U.sineMode j x := by
  simp only [sineMode, deriv_mul_const_field', deriv_const_mul_field',
    deriv_mul_const_field, deriv_const_mul_field]
  simp only [deriv_deriv_intervalSineMode, eigenvalue]
  ring

end CorrectionRectangle

end TiltedIsing.Impl
