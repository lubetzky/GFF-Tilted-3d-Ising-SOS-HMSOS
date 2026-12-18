-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftedResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorRows
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import Mathlib.Tactic

/-! # Spatial reserve in the finite-size shell error

The full inverse-square finite-size gain is compatible with a
stretched-exponential spatial weight. Apply the image comparison to
the propagator multiplied by a period-invariant weight. This strength
is needed for summing a marked finite-size error over the grid.
-/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The antiperiodic image defect on the half-period box still gains
two powers of the period after multiplication by a fixed spatial
weight in scale-one units. -/
theorem norm_taylorShellSymbol_sub_planar_weighted_le (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a d {L : ℝ}, 0 < L →
      ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
        ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a d) x -
          shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a d) x‖ *
            Real.exp (b * Real.sqrt (quotientRadius L x)) ≤ A * (32 / L^2 * (1 + 16 / L^2)) := by
  obtain ⟨C, β, hC, hβ, hdec⟩ := P.taylorShellSymbol_uniform_decay c0 hc
  let b := β / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let A := C * (16 : ℕ).factorial * b⁻¹ ^ 16 * Real.exp b
  refine ⟨A, b, by dsimp [A]; positivity, hb, ?_⟩
  intro z hz w a d L hL x hx₁ hx₂
  let m := P.taylorShellSymbol c0 z w a d
  let W (y : ℝ × ℝ) := Real.exp (b * Real.sqrt (quotientRadius L y))
  let G (y : ℝ × ℝ) := shellInverseFourierInterpolation m y * (W y : ℂ)
  have hG (y : ℝ × ℝ) : ‖G y‖ ≤ C * Real.exp (-b * Real.sqrt ‖y‖) := by
    have hweight := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (quotientRadius_le_norm L y)) hb.le
    dsimp only [G, W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (C * Real.exp (-β * Real.sqrt ‖y‖)) * Real.exp (b * Real.sqrt ‖y‖) :=
        mul_le_mul (hdec z hz w a d y) (Real.exp_le_exp.mpr hweight)
          (Real.exp_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [b]
        ring
  have hdom (y : ℝ × ℝ) : ‖G y‖ ≤ A * (latticeWeight y.1 * latticeWeight y.2) := by
    rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (planar_moment_le_of_decay hC.le hb hG y)
    gcongr <;> norm_num
  have hsum :
      (∑' j : ℤ × ℤ, imageSign j * G (x - (L * (j.1 : ℝ), L * (j.2 : ℝ)))) =
        torusProbeKernel c0 L m x * (W x : ℂ) := by
    rw [torusProbeKernel, irModeSum_eq_image hc m (P.taylorShellSymbol_contDiff c0 hc hz w a d)
      (P.taylorShellSymbol_eq_zero c0 hc z w a d) hL, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [G, W, quotientRadius, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul, mul_assoc]
  have h := norm_imageSeries_sub_le (G := G) (show 0 ≤ A by dsimp [A]; positivity)
    hdom hL x hx₁ hx₂
  rw [hsum, show G x = shellInverseFourierInterpolation m x * (W x : ℂ) from rfl,
    ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  exact h

/-- The same error bound holds across a seam, using the signed nearest
lift of the planar line. -/
theorem norm_taylorShellSymbol_sub_lift_weighted_le (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a d {L : ℝ}, 1 ≤ L →
      ∀ x : ℝ × ℝ,
        let v := nearestTaylorPeriod L x
        let u := nearestTaylorDisplacement L x
        ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a d) x -
          imageSign v * shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a d) u‖ *
            Real.exp (b * Real.sqrt (quotientRadius L x)) ≤ A / L^2 := by
  obtain ⟨A, b, hA, hb, hbound⟩ := P.norm_taylorShellSymbol_sub_planar_weighted_le c0 hc
  refine ⟨544 * A, b, by positivity, hb, ?_⟩
  intro z hz w a d L hL x
  dsimp only
  let m := P.taylorShellSymbol c0 z w a d
  let u := nearestTaylorDisplacement L x
  let v := nearestTaylorPeriod L x
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hv : x = u + (L * (v.1 : ℝ), L * (v.2 : ℝ)) := by
    dsimp only [u, v, nearestTaylorDisplacement]
    abel
  have htorus := torusProbeKernel_add_period c0 hLp.ne' m u v
  rw [← hv] at htorus
  have hradius : quotientRadius L u = quotientRadius L x := by
    simp only [u, nearestTaylorDisplacement, quotientRadius, Prod.fst_sub, Prod.snd_sub,
      circDist_sub_int_mul]
  have hu (y : ℝ) : |y - L * round (y / L)| ≤ L / 2 := by
    rw [show y - L * round (y / L) = L * (y / L - round (y / L)) by field_simp,
      abs_mul, abs_of_pos hLp]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round (y / L)) hLp.le]
  change ‖torusProbeKernel c0 L m x - imageSign v * shellInverseFourierInterpolation m u‖ * _ ≤ _
  rw [htorus, ← mul_sub, norm_mul, norm_imageSign, one_mul, ← hradius]
  refine (hbound z hz w a d hLp u (hu x.1) (hu x.2)).trans ?_
  have hL2 : (1 : ℝ) ≤ L^2 := one_le_pow₀ hL
  have hdiv : 16 / L^2 ≤ 16 := by
    simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) zero_lt_one hL2
  calc
    _ ≤ A * (32 / L^2 * 17) := by gcongr; linarith
    _ = _ := by ring

/-- The normalized spatial row of a marked shell difference is
(O(M^{-2})) when the scale-one period is at least (M). The mesh
condition is a bound in scale-one spatial units. -/
theorem taylorShellSymbol_lift_residual_row_le (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a d
      {L M : ℝ}, 1 ≤ M → M ≤ L → ∀ {N : ℕ}, 0 < N → L / N ≤ H → ∀ x : ℝ × ℝ,
      (L / N)^2 * (∑ j : Fin N × Fin N,
        let y := samplePoint L N j - x
        let v := nearestTaylorPeriod L y
        let u := nearestTaylorDisplacement L y
        ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a d) y -
          imageSign v * shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a d) u‖ *
            Real.exp (b * Real.sqrt (quotientRadius L y))) ≤ D / M^2 := by
  obtain ⟨A, b, hA, hb, hpoint⟩ := P.norm_taylorShellSymbol_sub_lift_weighted_le c0 hc
  obtain ⟨C, hC, hrow⟩ := sum_taylorAnchorKernel_le (a := b / 2) (by positivity) hH
  refine ⟨A * C, b / 2, by positivity, by positivity, ?_⟩
  intro z hz w a d L M hM hLM N hN hmesh x
  let m := P.taylorShellSymbol c0 z w a d
  let R (y : ℝ × ℝ) := ‖torusProbeKernel c0 L m y -
    imageSign (nearestTaylorPeriod L y) * shellInverseFourierInterpolation m (nearestTaylorDisplacement L y)‖
  have hL := hM.trans hLM
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hML2 : M^2 ≤ L^2 := pow_le_pow_left₀ (by linarith) hLM _
  have hdec (y : ℝ × ℝ) :
      R y * Real.exp (b / 2 * Real.sqrt (quotientRadius L y)) ≤
        A / M^2 * Real.exp (-(b / 2) * Real.sqrt (quotientRadius L y)) := by
    have h := hpoint z hz w a d hL y
    change R y * Real.exp (b * Real.sqrt (quotientRadius L y)) ≤ _ at h
    let s := Real.sqrt (quotientRadius L y)
    change R y * Real.exp (b / 2 * s) ≤ _
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_assoc,
      ← Real.exp_add, show b / 2 * s + b / 2 * s = b * s by ring]
    exact h.trans (div_le_div_of_nonneg_left hA.le (by positivity) hML2)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin N × Fin N, A / M^2 * taylorAnchorKernel (b / 2) L N x j := by
      refine Finset.sum_le_sum fun j _ => ?_
      let y := samplePoint L N j - x
      let Q := (L / N)^2
      change Q * (R y * Real.exp (b / 2 * Real.sqrt (quotientRadius L y))) ≤
        A / M^2 * (Q * Real.exp (-(b / 2) * Real.sqrt (quotientRadius L y)))
      rw [mul_left_comm (A / M^2) Q]
      exact mul_le_mul_of_nonneg_left (hdec y) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hrow hLp hN hmesh x) (by positivity)

end TiltedIsing.Impl.Reference.GMT20Parameters
