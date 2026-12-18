-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # The one-dimensional local Sobolev estimate -/

public section

open Set MeasureTheory

namespace TiltedIsing.Impl.RG

/-- On any interval of length at least one half, the square of a point
value is bounded by three times the local (H^1) energy. Applying this in
the two chart coordinates is the local (H^2) bound used for the box cutoffs. -/
theorem referenceLatticeChiralLocalSobolevLine_sq_le
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (a b x : ℝ) (hab : 1 / 2 ≤ b - a) (hx : x ∈ Icc a b) :
    f x ^ 2 ≤ 3 * ∫ s in Icc a b, (f s ^ 2 + f' s ^ 2) := by
  let q := fun x => f x ^ 2
  let g := fun x => f x ^ 2 + f' x ^ 2
  let E := ∫ y in Icc a b, g y
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hgc : Continuous g := (hfc.pow 2).add (hf'.pow 2)
  have hgi : IntegrableOn g (Icc a b) :=
    hgc.continuousOn.integrableOn_compact isCompact_Icc
  have hgn (y : ℝ) : 0 ≤ g y := by dsimp [g]; positivity
  have hEn : 0 ≤ E := integral_nonneg hgn
  have hq (y : ℝ) : HasDerivAt q (2 * f y * f' y) y := by
    convert (hf y).pow 2 using 1
    ring
  have hstep (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      ‖q v - q u‖ ≤ E := by
    refine (norm_sub_le_integral_of_norm_deriv_le_of_le (f := q) (B := g) huv
      (hfc.pow 2).continuousOn
      (fun y _ => (hq y).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall fun y _ => ?_)
      (hgc.intervalIntegrable u v)).trans ?_
    · rw [(hq y).deriv, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by dsimp [g]; nlinarith [sq_nonneg (f y + f' y)],
        by dsimp [g]; nlinarith [sq_nonneg (f y - f' y)]⟩
    · rw [intervalIntegral.integral_of_le huv]
      exact setIntegral_mono_set hgi
        (Filter.Eventually.of_forall hgn)
        (Filter.Eventually.of_forall fun y hy => ⟨hu.trans hy.1.le, hy.2.trans hv⟩)
  have hx' (y : ℝ) (hy : y ∈ Icc a b) : q x ≤ g y + E := by
    have hnorm : ‖q x - q y‖ ≤ E := by
      rcases le_total y x with h | h
      · exact hstep y x hy.1 hx.2 h
      · rw [norm_sub_rev]
        exact hstep x y hx.1 hy.2 h
    have h := (le_abs_self (q x - q y)).trans (by simpa [Real.norm_eq_abs] using hnorm)
    dsimp [q, g] at *
    linarith [sq_nonneg (f' y)]
  have he : IntegrableOn (fun _ : ℝ => E) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hqx : IntegrableOn (fun _ : ℝ => q x) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hi := setIntegral_mono_on hqx (hgi.add he) measurableSet_Icc hx'
  change (∫ _ in Icc a b, q x) ≤ (∫ y in Icc a b, g y + E) at hi
  rw [integral_add hgi he, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul] at hi
  have hvol : volume.real (Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [hvol] at hi
  change (b - a) * q x ≤ E + (b - a) * E at hi
  have hbound : E ≤ (2 * (b - a)) * E := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (b - a) by linarith) hEn
  have hfin : (b - a) * q x ≤ (b - a) * (3 * E) := by linarith
  exact le_of_mul_le_mul_left hfin (by linarith)

end TiltedIsing.Impl.RG
