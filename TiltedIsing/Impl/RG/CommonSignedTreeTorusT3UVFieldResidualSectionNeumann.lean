-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Sum the section matrix chains using the reduced inverse reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Matrix Matrix.Norms.Operator

/-- If the compensator factors through its reduced site space, the
geometric reserve is needed on that space. The sum of full section
chains is the right resolvent on the original jet indices. -/
theorem uvFieldResidualSection_hasSum_matrixPowers_of_reducedNorm
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (C : Matrix I I ℂ) (P : Matrix I A ℂ) (Q : Matrix A I ℂ)
    (hNorm : ‖Q * C.transpose * P‖ < 1) :
    HasSum (fun r : ℕ => P * Q * (-(C.transpose * (P * Q)))^r)
      (P * Q * (1 + C.transpose * (P * Q))⁻¹) := by
  let H := -(Q * C.transpose * P)
  let E := 1 + Q * C.transpose * P
  let D := 1 + C.transpose * (P * Q)
  have hH : ‖H‖ < 1 := by simpa only [H, norm_neg] using hNorm
  have hE : E = 1 - H := by simp only [E, H, sub_neg_eq_add]
  have hEdet : IsUnit E.det := by
    rw [hE, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_one_sub_of_norm_lt_one hH
  have hDdet : IsUnit D.det := by
    change IsUnit (1 + C.transpose * (P * Q)).det
    rw [← Matrix.mul_assoc C.transpose P Q, Matrix.det_one_add_mul_comm (C.transpose * P) Q,
      ← Matrix.mul_assoc Q C.transpose P]
    exact hEdet
  have hMove : E * Q = Q * D := by
    simp only [D, E, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have hRes : E⁻¹ * Q = Q * D⁻¹ := calc
    _ = E⁻¹ * (Q * D) * D⁻¹ := by
      rw [Matrix.mul_assoc E⁻¹, Matrix.mul_nonsing_inv_cancel_right _ _ hDdet]
    _ = Q * D⁻¹ := by
      rw [← hMove, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hEdet, Matrix.one_mul]
  have hStep : Q * (-(C.transpose * (P * Q))) = H * Q := by
    simp only [H, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hPow (r : ℕ) : P * Q * (-(C.transpose * (P * Q)))^r = P * H^r * Q := by
    induction r with
    | zero => simp only [pow_zero, Matrix.mul_one]
    | succ r ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc (P * H^r), hStep,
        ← Matrix.mul_assoc (P * H^r), Matrix.mul_assoc P, ← pow_succ]
  let L : Matrix A A ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun M => P * M * Q
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t M => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hSum : HasSum (fun r : ℕ => H^r) E⁻¹ := by
    rw [hE, Matrix.nonsing_inv_eq_ringInverse, NormedRing.inverse_one_sub _ hH]
    exact (summable_geometric_of_norm_lt_one hH).hasSum
  have hOut := L.toContinuousLinearMap.hasSum hSum
  change HasSum (fun r : ℕ => P * H^r * Q) (P * E⁻¹ * Q) at hOut
  rw [Matrix.mul_assoc P, hRes, ← Matrix.mul_assoc P] at hOut
  exact hOut.congr_fun hPow

end TiltedIsing.Impl.RG.Packet3
