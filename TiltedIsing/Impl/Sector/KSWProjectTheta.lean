-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWProjectGrid
public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaReflection

/-! # Conformal shape and theta correction in positive period order -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix TiltedIsing.Impl.RG
open scoped Matrix ComplexConjugate

noncomputable section

private theorem shape_smul (A : Hessian) {t : ℝ} (ht : 0 < t) :
    shape (t • A) = shape A := by
  have hd : (t • A).det = t ^ 2 * A.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have hs : Real.sqrt (t • A).det = t * Real.sqrt A.det := by
    rw [hd, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  unfold shape
  rw [hs]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show -((t : ℂ) * (A 0 1 : ℂ)) + Complex.I * ((t : ℂ) * (Real.sqrt A.det : ℂ)) =
    (t : ℂ) * (-(A 0 1 : ℂ) + Complex.I * (Real.sqrt A.det : ℂ)) by ring]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

private theorem sign_sq (T : RGTorusShape) : (referencePeriodSign T : ℝ) ^ 2 = 1 := by
  unfold referencePeriodSign
  split <;> norm_num

private theorem transformed_eq (T : RGTorusShape) (H : Hessian) :
    let B := T.basis
    let A : Hessian := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
    let s := (referencePeriodSign T : ℝ)
    let S : Hessian := !![s, 0; 0, 1]
    transformed (referencePeriods T) H = S * (A * H * A.transpose) * S := by
  let B := T.basis
  let C : Hessian := !![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)]
  let A : Hessian := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  let s := (referencePeriodSign T : ℝ)
  let S : Hessian := !![s, 0; 0, 1]
  have hs : s * s = 1 := by rw [← pow_two]; exact sign_sq T
  have hS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, hs, Matrix.mul_apply, Fin.sum_univ_two]
  have hS' : S.transpose = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hAC : A * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simpa [A, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
        (show _ from by first | exact B.right₁₁ | exact B.right₁₂ | exact B.right₂₁ | exact B.right₂₂)
  have hE : realPeriod (referencePeriods T) = S * C.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realPeriod, referencePeriods, S, C, s, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (realPeriod (referencePeriods T))⁻¹ = A.transpose * S := by
    apply Matrix.inv_eq_right_inv
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc C.transpose, ← Matrix.transpose_mul, hAC,
      Matrix.transpose_one, one_mul, hS]
  change transformed (referencePeriods T) H = S * (A * H * A.transpose) * S
  rw [transformed, hinv, Matrix.transpose_mul, hS', Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

private theorem shape_reflect (P : Hessian) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let S : Hessian := !![s, 0; 0, 1]
    shape (S * P * S) = if s = 1 then shape P else -conj (shape P) := by
  let S : Hessian := !![s, 0; 0, 1]
  have hS : S.det = s := by simp [S, Matrix.det_fin_two_of]
  have hdet : (S * P * S).det = P.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hS]
    rcases hs with rfl | rfl <;> ring
  have he₁ : (S * P * S) 0 1 = s * P 0 1 := by simp [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have he₂ : (S * P * S) 1 1 = P 1 1 := by simp [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  change shape (S * P * S) = _
  unfold shape
  rw [hdet, he₁, he₂]
  rcases hs with rfl | rfl
  · simp
  · simp only [neg_one_mul, Complex.ofReal_neg, neg_neg, map_div₀, map_add, map_mul,
      map_neg, Complex.conj_ofReal, Complex.conj_I]
    norm_num
    rw [← neg_div]
    congr 1
    ring

/-- KSW (8) transforms the reference Hessian to the project's conformal
shape, reflected precisely when the first period was reversed. -/
theorem referenceShape_eq (T : RGTorusShape) (σ : OpenDensitySimplex) :
    shape (transformed (referencePeriods T) (freeSectorNodeHessian σ)) =
      if referencePeriodSign T = 1 then freeSectorConformalShape T σ
      else -conj (freeSectorConformalShape T σ) := by
  let B := T.basis
  let A : Hessian := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  let H := freeSectorNodeHessian σ
  let P := A * H * A.transpose
  let s := (referencePeriodSign T : ℝ)
  have hs : s = 1 ∨ s = -1 := by dsimp [s, referencePeriodSign]; split <;> simp
  have hshape := transformed_eq T H
  change transformed (referencePeriods T) H = (!![s, 0; 0, 1] : Hessian) * P * !![s, 0; 0, 1] at hshape
  have hV : 0 < freeSectorVolume T := by
    rw [← referencePeriods_det T]
    exact_mod_cast referencePeriods_det_pos T
  have hk : 0 < freeSectorVolume T / Real.sqrt H.det :=
    div_pos hV (Real.sqrt_pos.mpr (freeSectorNodeHessian_posDef σ).det_pos)
  have hproj : freeSectorConformalShape T σ = shape P := by
    change shape ((freeSectorVolume T / Real.sqrt H.det) • P) = _
    exact shape_smul P hk
  rw [hshape, hproj, shape_reflect P s hs]
  by_cases h : referencePeriodSign T = 1
  · simp [h, s]
  · have hn : s ≠ 1 := by
      intro he
      apply h
      exact_mod_cast (show (referencePeriodSign T : ℝ) = 1 from he)
    simp [h, hn]

private theorem eta_eq (τ : ℂ) : eta τ = ModularForm.eta τ := by
  unfold eta ModularForm.eta
  congr 1
  · unfold Function.Periodic.qParam
    congr 1
    norm_num
    ring
  · exact tprod_congr fun n => by rw [ModularForm.eta_q_eq_cexp]

private theorem xi_coe (z : Circle × Circle) (τ : ℂ) :
    xi ((z.1 : ℂ), (z.2 : ℂ)) τ = freeSectorThetaCorrection z τ := by
  rw [xi, eta_eq]
  rfl

/-- The one-node KSW correction equals the project correction for both
period orders. Reversing the first generator conjugates the shape
with an additional minus sign and inverts its relative character. -/
theorem referenceTheta_eq (T : RGTorusShape) (σ : OpenDensitySimplex) (θ : Circle × Circle) :
    xi (referencePeriodCharacter T θ) (shape (transformed (referencePeriods T) (freeSectorNodeHessian σ))) =
      freeSectorThetaCorrection θ (freeSectorConformalShape T σ) := by
  rw [referenceShape_eq]
  have hs : referencePeriodSign T = 1 ∨ referencePeriodSign T = -1 := by
    unfold referencePeriodSign
    split <;> simp
  rcases hs with h | h
  · simpa only [h, ite_true, referencePeriodCharacter, zpow_one] using
      xi_coe θ (freeSectorConformalShape T σ)
  · simp only [h, show (-1 : ℤ) ≠ 1 by decide, ite_false, referencePeriodCharacter,
      _root_.zpow_neg_one]
    rw [← Circle.coe_inv]
    exact (xi_coe (θ.1⁻¹, θ.2) _).trans (freeSectorThetaCorrection_reflect_fst θ _)

end

end TiltedIsing.KSWDraft

end
