-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeDifferenceGram
import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # Charge the patch border only at deleted contraction slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace ComplexConjugate

/-- Apply the patch to all the original columns before estimating the
minor. Only the deleted slots enter the additional Gram cost. Thus
the border for a marked residual entry costs one more deletion than
the selected tree, including for a unary tree. -/
theorem vacuumFirstChange_borderedMinor_le_of_patchGram
    {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (rows cols : I ⊕ J ≃ K) (C A : Matrix K K ℂ) (U V : K → H)
    (hGram : ∀ i j, (C * A) i j = ⟪U i, V j⟫_ℂ)
    {B : ℝ} (hB : ∀ i, (∑ j, ‖A (cols (.inr i)) j‖^2) ≤ B) :
    ‖(C.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det‖ * ‖A.det‖ ≤
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖V j‖) *
        Real.exp (((1 + B) / 2) * Fintype.card J) := by
  let E : Matrix K J ℂ := fun i j => if i = rows (.inr j) then 1 else 0
  let F : Matrix J K ℂ := fun i j => if j = cols (.inr i) then 1 else 0
  let P (i : K) : EuclideanSpace ℂ J := WithLp.toLp 2 (E i)
  let Q (j : K) : EuclideanSpace ℂ J := WithLp.toLp 2 fun i => A (cols (.inr i)) j
  let W := EuclideanSpace ℂ J
  let b (i : J) : W := EuclideanSpace.single i 1
  let L : K ⊕ J → WithLp 2 (H × WithLp 2 (W × W))
    | .inl i => WithLp.toLp 2 (U i, WithLp.toLp 2 (P i, 0))
    | .inr i => WithLp.toLp 2 (0, WithLp.toLp 2 (0, b i))
  let R : K ⊕ J → WithLp 2 (H × WithLp 2 (W × W))
    | .inl j => WithLp.toLp 2 (V j, WithLp.toLp 2 (0, Q j))
    | .inr j => WithLp.toLp 2 (0, WithLp.toLp 2 (b j, 0))
  let M := fromBlocks (C * A) E (F * A) (0 : Matrix J J ℂ)
  have hF (i : J) (j : K) : (F * A) i j = A (cols (.inr i)) j := by
    rw [Matrix.mul_apply]
    simp only [F, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hM (i j : K ⊕ J) : M i j = ⟪L i, R j⟫_ℂ := by
    rcases i with i | i <;> rcases j with j | j
    · change (C * A) i j = ⟪U i, V j⟫_ℂ + (⟪P i, (0 : W)⟫_ℂ + ⟪(0 : W), Q j⟫_ℂ)
      simpa using hGram i j
    · change E i j = ⟪U i, (0 : H)⟫_ℂ + (⟪P i, b j⟫_ℂ + ⟪(0 : W), 0⟫_ℂ)
      rw [show ⟪P i, b j⟫_ℂ = (1 : ℂ) * conj (E i j) from EuclideanSpace.inner_single_right ..]
      simp [E, apply_ite conj]
    · change (F * A) i j = ⟪(0 : H), V j⟫_ℂ + (⟪(0 : W), 0⟫_ℂ + ⟪b i, Q j⟫_ℂ)
      rw [show ⟪b i, Q j⟫_ℂ = conj (1 : ℂ) * A (cols (.inr i)) j from
        EuclideanSpace.inner_single_left ..]
      simpa using hF i j
    · change (0 : ℂ) = ⟪(0 : H), 0⟫_ℂ + (⟪(0 : W), b j⟫_ℂ + ⟪b i, (0 : W)⟫_ℂ)
      simp
  let e := (Fintype.equivFin (K ⊕ J)).symm
  have hdet : ‖M.det‖ ≤ (∏ i, ‖L i‖) * ∏ j, ‖R j‖ := by
    have hm : M.submatrix e e = Matrix.of fun i j => ⟪L (e i), R (e j)⟫_ℂ := by
      ext i j
      exact hM _ _
    have h := gramHadamardNode (Fintype.card (K ⊕ J)) (L ∘ e) (R ∘ e)
    simp only [Function.comp_apply] at h
    rw [← hm, det_submatrix_equiv_self, e.prod_comp (fun i => ‖L i‖),
      e.prod_comp (fun i => ‖R i‖)] at h
    exact h
  have hL (i : K) : ‖L (.inl i)‖^2 = ‖U i‖^2 + ‖P i‖^2 := by
    simp [L, WithLp.prod_norm_sq_eq_of_L2]
  have hR (j : K) : ‖R (.inl j)‖^2 = ‖V j‖^2 + ‖Q j‖^2 := by
    simp [R, WithLp.prod_norm_sq_eq_of_L2]
  have hb (i : J) : ‖b i‖ = 1 := (PiLp.norm_single 2 (fun _ : J => ℂ) i 1).trans norm_one
  have hL' (i : J) : ‖L (.inr i)‖ = 1 := by simp [L, hb]
  have hR' (i : J) : ‖R (.inr i)‖ = 1 := by simp [R, hb]
  have hLeft (i : K) : ‖L (.inl i)‖ ≤ max 1 ‖U i‖ * Real.exp (‖P i‖^2 / 2) :=
    (le_max_right _ _).trans (vacuumFirstChange_paddedNorm_le_of_sq_le
      (norm_nonneg _) (norm_nonneg _) (sq_nonneg _) (hL i).le)
  have hRight (j : K) : ‖R (.inl j)‖ ≤ max 1 ‖V j‖ * Real.exp (‖Q j‖^2 / 2) :=
    (le_max_right _ _).trans (vacuumFirstChange_paddedNorm_le_of_sq_le
      (norm_nonneg _) (norm_nonneg _) (sq_nonneg _) (hR j).le)
  have hp : (∑ i, ‖P i‖^2) = Fintype.card J := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    simp only [P, E, PiLp.toLp_apply, apply_ite norm, norm_one, norm_zero, ite_pow,
      one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hq : (∑ j, ‖Q j‖^2) ≤ B * Fintype.card J := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun i _ => hB i)).trans_eq (by simp [nsmul_eq_mul, mul_comm])
  rw [← vacuumFirstChange_borderedMinor_mul_det rows cols C A]
  refine hdet.trans ?_
  simp only [Fintype.prod_sum_type, hL', hR', Finset.prod_const_one, mul_one]
  refine (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hLeft i))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hRight i))
    (by positivity) (by positivity)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
    mul_mul_mul_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  simp only [← Finset.sum_div, hp]
  linarith only [hq]

end TiltedIsing.Impl.RG.Packet3

