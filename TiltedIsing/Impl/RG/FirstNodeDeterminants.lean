-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Summing actual residual determinants over external choices

Step 3 of the proof of Proposition 5.12 [`st:first-node`]. The sum here contains the determinants themselves.
Unbalanced choices vanish; balanced choices use the remaining Gram
matrix, including the empty determinant. No determinant estimate is an
assumption of the summation theorem.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Enumeration of the retained occurrence slots after deleting the
external set. This enumeration only chooses a determinant orientation. -/
noncomputable def firstNodeRetained {n : ℕ} (S : Finset (Fin n)) :
    Fin Sᶜ.card ≃ ↥Sᶜ :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm

theorem firstNodeRetained_prod {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∏ i, f (firstNodeRetained S i)) = ∏ i ∈ Sᶜ, f i := by
  rw [Equiv.prod_comp (firstNodeRetained S) (fun i : ↥Sᶜ => f i)]
  exact Finset.prod_coe_sort _ _

/-- Norm of the residual determinant for one external-field choice.
The value is zero for an unbalanced integrated word, as its Gaussian
expectation vanishes. -/
noncomputable def firstNodeResidualDeterminant {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W B : Fin n → E) (X Y : Finset (Fin n)) : ℝ :=
  if h : Xᶜ.card = Yᶜ.card then
    ‖(Matrix.of fun (i j : Fin Xᶜ.card) =>
      ⟪W (firstNodeRetained X i),
        B (firstNodeRetained Y (Fin.cast h j))⟫_ℂ).det‖ else 0

theorem firstNodeResidualDeterminant_nonneg {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W B : Fin n → E) (X Y : Finset (Fin n)) :
    0 ≤ firstNodeResidualDeterminant W B X Y := by
  unfold firstNodeResidualDeterminant
  split_ifs <;> positivity

/-- Gram–Hadamard for every external-field deletion, with no factorial
and with no loss on the occurrences that were deleted. -/
theorem firstNodeResidualDeterminant_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W B : Fin n → E) (X Y : Finset (Fin n)) :
    firstNodeResidualDeterminant W B X Y ≤
      (∏ i ∈ Xᶜ, ‖W i‖)*(∏ j ∈ Yᶜ, ‖B j‖) := by
  unfold firstNodeResidualDeterminant
  split_ifs with h
  · have hg := gramHadamardNode Xᶜ.card
      (fun i => W (firstNodeRetained X i))
      (fun j => B (firstNodeRetained Y (Fin.cast h j)))
    rw [firstNodeRetained_prod X (fun i => ‖W i‖)] at hg
    apply hg.trans_eq
    congr 1
    change (∏ j, (fun j => ‖B (firstNodeRetained Y j)‖) ((finCongr h) j)) = _
    exact (Equiv.prod_comp (finCongr h) (fun j => ‖B (firstNodeRetained Y j)‖)).trans
      (firstNodeRetained_prod Y (fun i => ‖B i‖))
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The full sum of absolute residual determinants multiplied by the
costs of their actual external occurrences. -/
noncomputable def firstNodeDeterminantChoiceSum {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W B : Fin n → E) (we be : Fin n → ℝ) : ℝ :=
  ∑ X : Finset (Fin n), ∑ Y : Finset (Fin n),
    ((∏ i ∈ X, we i)*(∏ j ∈ Y, be j))*firstNodeResidualDeterminant W B X Y

/-- The actual determinant sum is bounded by the occurrence envelope.
Discarding incompatible choices or fixing tree endpoints only removes
nonnegative terms. -/
theorem firstNodeDeterminantChoiceSum_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W B : Fin n → E) (we be : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ we i) (hb : ∀ i, 0 ≤ be i) :
    firstNodeDeterminantChoiceSum W B we be ≤
      firstNodeOccurrenceEnvelope we (fun i => ‖W i‖) be (fun i => ‖B i‖) := by
  classical
  unfold firstNodeDeterminantChoiceSum firstNodeOccurrenceEnvelope firstNodeChoiceSum
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro X _
  apply Finset.sum_le_sum
  intro Y _
  have hnonneg : 0 ≤ (∏ i ∈ X, we i)*(∏ j ∈ Y, be j) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i) (Finset.prod_nonneg fun i _ => hb i)
  have h := mul_le_mul_of_nonneg_left (firstNodeResidualDeterminant_le W B X Y) hnonneg
  apply h.trans_eq
  ring_nf
  congr 2
  · apply Finset.prod_congr
    · ext i
      simp
    · intro i _
      rfl
  · ext i
    simp

end TiltedIsing.Impl.RG
