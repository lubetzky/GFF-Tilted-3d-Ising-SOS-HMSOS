-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftDeterminant
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftedResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTranslation
import Mathlib.Tactic

/-! # Antiperiodic transport of a common residual lift -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem imageSign_eq_zsgn (γ : ℤ × ℤ) : imageSign γ = zsgn (γ.1 + γ.2) := by
  simp [imageSign, zsgn, neg_one_zpow_eq_ite]

private theorem imageSign_sub_eq (a b : ℤ × ℤ) :
    imageSign (a-b) = imageSign a * imageSign b := by
  simp only [imageSign_eq_zsgn, Prod.fst_sub, Prod.snd_sub]
  rw [show a.1 - b.1 + (a.2 - b.2) = (a.1+a.2) - (b.1+b.2) by ring, zsgn_sub]

/-- Translate a lift along the two physical periods. -/
@[expose] def TaylorLiftSite.addPeriod (x : TaylorLiftSite) (L : ℝ) (a : ℤ × ℤ) : TaylorLiftSite :=
  { x with position := x.position + (L * (a.1 : ℝ), L * (a.2 : ℝ)) }

/-- An individual choice of lifted row and column positions contributes
its antiperiodic signs to whole rows and columns, respectively. -/
theorem taylorLiftMatrix_addPeriod (P : GMT20Parameters) (c0 L : ℝ) (hL : L ≠ 0)
    (z : ℂ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → TaylorLiftSite)
    (a b : Fin n → ℤ × ℤ) :
    taylorLiftMatrix P c0 z B (fun i => (x i).addPeriod L (a i))
        (fun j => (y j).addPeriod L (b j)) (torusProbeKernel c0 L) =
      Matrix.diagonal (fun i => imageSign (a i)) *
        taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L) *
        Matrix.diagonal (fun j => imageSign (b j)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [taylorLiftMatrix, Matrix.of_apply, TaylorLiftSite.addPeriod]
  by_cases h : (x i).chirality = (y j).chirality
  · have hd : (y j).position + (L * ((b j).1 : ℝ), L * ((b j).2 : ℝ)) -
        ((x i).position + (L * ((a i).1 : ℝ), L * ((a i).2 : ℝ))) =
        ((y j).position - (x i).position) +
          (L * ((b j - a i).1 : ℝ), L * ((b j - a i).2 : ℝ)) := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Int.cast_sub] <;> ring
    rw [hd, torusProbeKernel_add_period c0 hL, imageSign_sub_eq]
    simp only [h, ite_true]
    ring
  · simp [h]

/-- The residual determinant defect has the same norm before and
after the exact antiperiodic transport along a common lift. -/
theorem norm_taylorLiftMatrix_det_sub_signedPlanar_eq (P : GMT20Parameters)
    (c0 L : ℝ) (hL : L ≠ 0) (z : ℂ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → TaylorLiftSite) (a b : Fin n → ℤ × ℤ) :
    let x' i := (x i).addPeriod L (a i)
    let y' j := (y j).addPeriod L (b j)
    let Q := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
    let s := (∏ i, imageSign (a i)) * ∏ j, imageSign (b j)
    ‖(taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)).det - s * Q.det‖ =
      ‖(taylorLiftMatrix P c0 z B x' y' (torusProbeKernel c0 L)).det - Q.det‖ := by
  dsimp only
  let Q := taylorLiftMatrix P c0 z B (fun i => (x i).addPeriod L (a i))
    (fun j => (y j).addPeriod L (b j)) shellInverseFourierInterpolation
  let s := (∏ i, imageSign (a i)) * ∏ j, imageSign (b j)
  let T := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
  change ‖T.det - s * Q.det‖ = ‖_ - Q.det‖
  rw [taylorLiftMatrix_addPeriod P c0 L hL, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal]
  have hs' (k : ℤ × ℤ) : imageSign k * imageSign k = 1 := by unfold imageSign; split_ifs <;> norm_num
  have hs : s*s = 1 := by
    dsimp [s]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [hs', Finset.prod_const_one, one_mul]
  have hsNorm : ‖s‖ = 1 := by simp [s, norm_mul, norm_prod, norm_imageSign]
  have hmul : s * (T.det - s * Q.det) = (∏ i, imageSign (a i)) * T.det *
      (∏ j, imageSign (b j)) - Q.det := by
    rw [mul_sub, ← mul_assoc, hs, one_mul]
    dsimp [s]
    ring
  rw [← one_mul ‖T.det - s * Q.det‖, ← hsNorm, ← norm_mul, hmul]

end TiltedIsing.Impl.Reference.GMT20Parameters
