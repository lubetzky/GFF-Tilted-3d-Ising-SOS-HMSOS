-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson
public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPeriodization
import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Continuity of matrix Gaussian periodizations -/

public section

open MeasureTheory
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

/-- The Gaussian pulled back by a period matrix to the sampling plane. -/
@[expose] noncomputable def referenceLatticePulledGaussian
    (B : Matrix (Fin 2) (Fin 2) ℝ) (y : ReferenceSamplingPlane) : ℂ :=
  (Real.pi⁻¹ * Real.exp (-(momentumNorm
    (referenceLatticeMatrixApply B (y.ofLp 0, y.ofLp 1))) ^ 2) : ℝ)

/-- A matrix Gaussian has a continuous periodization for every invertible matrix. -/
theorem referenceLatticePulledGaussian_periodized_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Continuous (referenceUV_periodized
      (fun x : Fin 2 → ℝ => referenceLatticePulledGaussian B (WithLp.toLp 2 x))) := by
  let E := referenceLatticeEntrySum B⁻¹ + 1
  let C := Real.sqrt 2 * E * Real.sqrt 2
  have hE : 0 < E := by dsimp [E, referenceLatticeEntrySum]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let a := (2 * C ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (summable_lattice_gaussian ha).mul_left (Real.pi⁻¹ * Real.exp a)
  apply referenceLattice_periodized_continuous_of_continuous_majorant
    (referenceLatticePulledGaussian B) ?_ _ hs
  · intro z x
    let y : ℝ × ℝ := ((x 0).val + z.1, (x 1).val + z.2)
    have hy := referenceLatticeMatrixApply_coercive_of_inverse_bound B hB E hE.le
      (by dsimp [E]; linarith) y
    change momentumNorm y ≤ C * momentumNorm (referenceLatticeMatrixApply B y) at hy
    have hy0 := momentumNorm_nonneg y
    have hb0 := momentumNorm_nonneg (referenceLatticeMatrixApply B y)
    have hy2 : momentumNorm y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
      unfold momentumNorm
      exact Real.sq_sqrt (by positivity)
    have hsq : y.1 ^ 2 + y.2 ^ 2 ≤ C ^ 2 *
        momentumNorm (referenceLatticeMatrixApply B y) ^ 2 := by
      nlinarith [sq_nonneg (C * momentumNorm (referenceLatticeMatrixApply B y) - momentumNorm y)]
    have hx0 := (x 0).property
    have hx1 := (x 1).property
    have hx0sq : (x 0).val ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x 0).val + 1 / 2 by linarith [hx0.1]) (show (x 0).val - 1 / 2 ≤ 0 by linarith [hx0.2])]
    have hx1sq : (x 1).val ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x 1).val + 1 / 2 by linarith [hx1.1]) (show (x 1).val - 1 / 2 ≤ 0 by linarith [hx1.2])]
    have hz : (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ 2 * (y.1 ^ 2 + y.2 ^ 2) + 1 := by
      dsimp [y]
      nlinarith [sq_nonneg (2 * (x 0).val + (z.1 : ℝ)),
        sq_nonneg (2 * (x 1).val + (z.2 : ℝ)),
        sq_nonneg ((x 0).val - 1 / 2), sq_nonneg ((x 0).val + 1 / 2),
        sq_nonneg ((x 1).val - 1 / 2), sq_nonneg ((x 1).val + 1 / 2)]
    have hd : a * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2) ≤
        momentumNorm (referenceLatticeMatrixApply B y)^2 + a := by
      have hh : (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤
          2 * C^2 * momentumNorm (referenceLatticeMatrixApply B y)^2 + 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left hh ha.le
      dsimp [a] at hm ⊢
      have hn : 2 * C^2 ≠ 0 := by positivity
      field_simp at hm ⊢
      nlinarith
    simp only [referenceLatticePulledGaussian, PiLp.toLp_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] 
    change ‖((Real.pi⁻¹ * Real.exp (-(momentumNorm (referenceLatticeMatrixApply B y)) ^ 2) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
    apply Real.exp_le_exp.mpr
    nlinarith
  · unfold referenceLatticePulledGaussian momentumNorm referenceLatticeMatrixApply
    fun_prop

/-- The pulled-back Gaussian is integrable for an invertible period matrix. -/
theorem referenceLatticePulledGaussian_integrable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Integrable (referenceLatticePulledGaussian B) := by
  let E := referenceLatticeEntrySum B⁻¹ + 1
  let C := Real.sqrt 2 * E * Real.sqrt 2
  have hE : 0 < E := by dsimp [E, referenceLatticeEntrySum]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let a : ℝ := (C ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : Integrable (fun y : ReferenceSamplingPlane =>
      (Real.exp (-a * ‖y‖ ^ 2) : ℝ)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ReferenceSamplingPlane) (b := (a : ℂ)) (by simpa using ha) 0 0).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  apply hg.const_mul Real.pi⁻¹ |>.mono' ?_ ?_
  · unfold referenceLatticePulledGaussian momentumNorm referenceLatticeMatrixApply
    fun_prop
  · filter_upwards with y
    let x : ℝ × ℝ := (y.ofLp 0, y.ofLp 1)
    have hc := referenceLatticeMatrixApply_coercive_of_inverse_bound B hB E hE.le
      (by dsimp [E]; linarith) x
    change momentumNorm x ≤ C * momentumNorm (referenceLatticeMatrixApply B x) at hc
    have hx : momentumNorm x ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      unfold momentumNorm x
      rw [Real.sq_sqrt (by positivity)]
    have hn := momentumNorm_nonneg x
    have hm := momentumNorm_nonneg (referenceLatticeMatrixApply B x)
    have hs : ‖y‖ ^ 2 ≤ C ^ 2 * momentumNorm (referenceLatticeMatrixApply B x) ^ 2 := by
      nlinarith [sq_nonneg (C * momentumNorm (referenceLatticeMatrixApply B x) - momentumNorm x)]
    have hd : a * ‖y‖ ^ 2 ≤ momentumNorm (referenceLatticeMatrixApply B x) ^ 2 := by
      dsimp [a]
      apply (inv_mul_le_iff₀ (by positivity : 0 < C^2)).2
      simpa [mul_comm] using hs
    change ‖((Real.pi⁻¹ * Real.exp (-(momentumNorm (referenceLatticeMatrixApply B x)) ^ 2) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
    exact Real.exp_le_exp.mpr (by linarith)

/-- Shifted Poisson summation for the pulled Gaussian, once its Fourier
samples are known to be summable. -/
theorem referenceLatticePulledGaussian_poisson_of_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (hs : Summable (fun n : Fin 2 → ℤ =>
      𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n)))
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, referenceLatticePulledGaussian B
      (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) :=
  referenceLattice_shifted_poisson_of_integrable _
    (referenceLatticePulledGaussian_integrable B hB) hs
    (referenceLatticePulledGaussian_periodized_continuous B hB) a

end TiltedIsing.Impl.RG
