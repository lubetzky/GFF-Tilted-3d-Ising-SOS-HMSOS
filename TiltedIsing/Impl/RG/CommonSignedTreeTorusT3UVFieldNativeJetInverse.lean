-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Read the absorbed native receiving map and covariance on the quotient jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Matrix

private theorem uvField_mul_resolvent
    {m d : ℕ} (E : Matrix (Fin m) (Fin d) ℂ) (F : Matrix (Fin d) (Fin m) ℂ)
    (h : IsUnit (1 + F * E).det) :
    IsUnit (1 + E * F).det ∧ (1 + E * F)⁻¹ * E = E * (1 + F * E)⁻¹ := by
  have h' : IsUnit (1 + E * F).det := by
    rwa [Matrix.det_one_add_mul_comm]
  refine ⟨h', ?_⟩
  calc
    (1 + E * F)⁻¹ * E =
        (1 + E * F)⁻¹ * (E * (1 + F * E)) * (1 + F * E)⁻¹ := by
      rw [Matrix.mul_assoc _ (E * _) _, Matrix.mul_nonsing_inv_cancel_right _ _ h]
    _ = (1 + E * F)⁻¹ * ((1 + E * F) * E) * (1 + F * E)⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = E * (1 + F * E)⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h', Matrix.one_mul]

private theorem uvField_mul_inverse_of_intertwining
    {m d : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (E : Matrix (Fin m) (Fin d) ℂ) (hA : IsUnit A.det) (hD : IsUnit D.det)
    (h : A * E = E * D) :
    A⁻¹ * E = E * D⁻¹ := by
  calc
    A⁻¹ * E = A⁻¹ * (E * D) * D⁻¹ := by
      rw [Matrix.mul_assoc _ (E * D), Matrix.mul_nonsing_inv_cancel_right _ _ hD]
    _ = A⁻¹ * (A * E) * D⁻¹ := by rw [h]
    _ = E * D⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

/-- On the complete section, both dressed receiving maps and the internal
dressed covariance read the same grid inverse. The nonvanishing guard
is on the compensator denominator. The underlying covariance may be
singular. -/
theorem uvField_nativeJetLift_inverse_readbacks
    {m d : ℕ} (B W : Matrix (Fin m) (Fin d) ℂ)
    (g a : Fin d → ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (hJ : B.transpose * J * W = Matrix.diagonal a)
    (hden : ∀ i, 1 + g i * a i ≠ 0) :
    let C := B * Matrix.diagonal g * W.transpose
    let D := Matrix.diagonal (fun i => (1 + g i * a i)⁻¹)
    (1 + J.transpose * C).det ≠ 0 ∧
      (1 + C * J.transpose)⁻¹ * B = B * D ∧
      (1 + J.transpose * C).transpose⁻¹ * W = W * D ∧
      C * (1 + J.transpose * C)⁻¹ = B * Matrix.diagonal (fun i =>
        g i * (1 + g i * a i)⁻¹) * W.transpose := by
  intro C D
  let G := Matrix.diagonal g
  let F := G * W.transpose * J.transpose
  let H := Matrix.diagonal (fun i => 1 + g i * a i)
  have hJT : W.transpose * J.transpose * B = Matrix.diagonal a := by
    have h := congrArg Matrix.transpose hJ
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using h
  have hFB : 1 + F * B = H := by
    rw [show F * B = G * (W.transpose * J.transpose * B) by
      simp only [F, Matrix.mul_assoc], hJT, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  have hBF : B * F = C * J.transpose := by
    simp only [F, G, C, Matrix.mul_assoc]
  have hH : IsUnit H.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
  have hHD : H * D = 1 := by
    dsimp only [H, D]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (hden i))
  have hHi : H⁻¹ = D := by
    calc
      H⁻¹ = H⁻¹ * (H * D) := by rw [hHD, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH, Matrix.one_mul]
  obtain ⟨hB, hBi⟩ := uvField_mul_resolvent B F (by rwa [hFB])
  rw [hBF, hFB, hHi] at hBi
  rw [hBF] at hB
  have hA : IsUnit (1 + J.transpose * C).det := by
    rwa [Matrix.det_one_add_mul_comm]
  have hAt : IsUnit (1 + J.transpose * C).transpose.det := by
    rwa [Matrix.det_transpose]
  have hCt : C.transpose = W * G * B.transpose := by
    simp only [C, G, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hW : (1 + J.transpose * C).transpose * W = W * H := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCt, ← hFB, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    congr 1
    simpa only [F, Matrix.mul_assoc] using
      congrArg (fun M => W * (G * M)) (hJ.trans hJT.symm)
  have hC : (1 + C * J.transpose) * C = C * (1 + J.transpose * C) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hCi := uvField_mul_inverse_of_intertwining _ _ C hB hA hC
  refine ⟨isUnit_iff_ne_zero.mp hA, hBi, ?_, ?_⟩
  · rw [← hHi]
    exact uvField_mul_inverse_of_intertwining _ _ W hAt hH hW
  · calc
      C * (1 + J.transpose * C)⁻¹ = (1 + C * J.transpose)⁻¹ * C := hCi.symm
      _ = ((1 + C * J.transpose)⁻¹ * B) * G * W.transpose := by
        exact (Matrix.mul_assoc _ (B * G) _).symm.trans
          (congrArg (fun M => M * W.transpose) (Matrix.mul_assoc _ B G).symm)
      _ = (B * Matrix.diagonal (fun i => g i * (1 + g i * a i)⁻¹)) * W.transpose := by
        rw [hBi, Matrix.mul_assoc B D G]
        dsimp only [D, G]
        rw [Matrix.diagonal_mul_diagonal]
        rw [show (fun i => (1 + g i * a i)⁻¹ * g i) =
            (fun i => g i * (1 + g i * a i)⁻¹) from funext fun i => mul_comm _ _]

end TiltedIsing.Impl.RG.Packet3
