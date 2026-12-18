-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellDecay
public import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Analysis.Complex.Exponential

/-! # Stretched-exponential rows for the derivative covariance

The moment bound is deduced from the common planar exponential, giving
one image-row constant for the family before the scale and volume are
chosen. The weight uses the antiperiodic square torus quotient.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

/-- A common stretched exponential pays the polynomial moments of the image sum. -/
theorem planar_moment_le_of_decay {G : (ℝ × ℝ) → ℂ} {C d : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d)
    (hG : ∀ x, ‖G x‖ ≤ C * Real.exp (-d * Real.sqrt ‖x‖)) (x : ℝ × ℝ) :
    ‖G x‖ * ((1 + |x.1|)^4 * (1 + |x.2|)^4) ≤
      C * (16 : ℕ).factorial * d⁻¹ ^ 16 * Real.exp d := by
  let u := Real.sqrt ‖x‖
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hsq : u^2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
  have h₁ : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h₂ : |x.2| ≤ ‖x‖ := norm_snd_le x
  have hb : 1 + ‖x‖ ≤ (1 + u)^2 := by nlinarith
  have hp : (1 + |x.1|)^4 * (1 + |x.2|)^4 ≤ (1 + u)^16 := by
    calc
      _ ≤ ((1 + u)^2)^4 * ((1 + u)^2)^4 := by gcongr <;> linarith
      _ = _ := by ring
  have he := Real.pow_div_factorial_le_exp (x := d * (1 + u)) (by positivity) 16
  have hfac : (0 : ℝ) < (16 : ℕ).factorial := by positivity
  rw [div_le_iff₀ hfac, mul_pow, mul_comm (Real.exp _)] at he
  have hpoly : (1 + u)^16 ≤ (16 : ℕ).factorial * d⁻¹ ^ 16 * Real.exp (d * (1 + u)) := by
    -- Divide the exponential-series bound by the positive power of d.
    have h := (le_div_iff₀ (show 0 < d^16 by positivity)).mpr
      (show (1 + u)^16 * d^16 ≤ _ by simpa only [mul_comm ((1 + u)^16)] using he)
    simpa [div_eq_mul_inv, inv_pow, mul_right_comm] using h
  calc
    _ ≤ (C * Real.exp (-d * u)) * ((16 : ℕ).factorial * d⁻¹ ^ 16 * Real.exp (d * (1 + u))) :=
      mul_le_mul (hG x) (hp.trans hpoly) (by positivity) (by positivity)
    _ = C * (16 : ℕ).factorial * d⁻¹ ^ 16 *
        (Real.exp (-d * u) * Real.exp (d * (1 + u))) := by ring
    _ = _ := by rw [← Real.exp_add, show -d * u + d * (1 + u) = d by ring]

/-- The family of scale-one derivative symbols admits a uniform
weighted antiperiodic image-row bound. -/
theorem taylorShellSymbol_imageBound (hc : 0 < c0) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b {L : ℝ}, 0 < L → ∀ x : ℝ × ℝ,
        ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a b) x‖ *
          Real.exp (d / 2 * Real.sqrt (quotientRadius L x)) ≤
          A * (imageRow L x.1 * imageRow L x.2) := by
  obtain ⟨C, d, hC, hd, hG⟩ := P.taylorShellSymbol_uniform_decay c0 hc
  let K : ℝ := C * (16 : ℕ).factorial * d⁻¹ ^ 16 * Real.exp d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt (C * K), d, Real.sqrt_pos_of_pos (mul_pos hC hK), hd, ?_⟩
  intro z hz w a b L hL x
  have hdec := hG z hz w a b
  exact norm_torusProbeKernel_sqrtWeight_le_of_decay_and_moment c0 hc
    (P.taylorShellSymbol c0 z w a b) (P.taylorShellSymbol_contDiff c0 hc hz w a b)
    (P.taylorShellSymbol_eq_zero c0 hc z w a b)
    hC.le hK.le hd.le hdec (planar_moment_le_of_decay hC.le hd hdec) hL x

/-- Sum over the translated grid with a common constant for the rescaled
symbols. Multiplying the symbol by the scale power of the propagator
gives the physical tree-line bound. -/
theorem taylorShellSymbol_gridRow (hc : 0 < c0) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ (x : ℝ × ℝ) (flip : Bool),
        (L / N)^2 * (∑ j : Fin N × Fin N,
          let y := samplePoint L N j - x
          ‖torusProbeKernel c0 L
            (fun q => P.taylorShellSymbol c0 z w a b ((2 : ℝ)^k • q)) (if flip then -y else y)‖ *
            Real.exp (d / 2 * Real.sqrt (quotientRadius (L / 2^k) (((2 : ℝ)^k)⁻¹ • y)))) ≤ D := by
  obtain ⟨A, d, hA, hd, hbound⟩ := P.taylorShellSymbol_imageBound c0 hc
  refine ⟨A * (2 * (1 + Real.pi / c0))^2, d, by positivity, hd, ?_⟩
  intro z hz w a b k L hL N hN hm x flip
  exact torusProbeKernel_sampleRow_sqrtWeight_le_of_imageBound c0 hc
    (P.taylorShellSymbol c0 z w a b) (P.taylorShellSymbol_eq_zero c0 hc z w a b)
    hA.le (hbound z hz w a b) k hL hN hm x flip

end TiltedIsing.Impl.Reference.GMT20Parameters
