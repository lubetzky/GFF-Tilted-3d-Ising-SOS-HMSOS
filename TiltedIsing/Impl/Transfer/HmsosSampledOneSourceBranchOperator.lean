-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
import Mathlib.Tactic

/-! # Linear branching maps from signed source columns -/

public section

namespace TiltedIsing.Impl.RG

/-- Extend the four local and the weighted remainder columns to the
physical product chart. Column bounds include the marked branch's
ordinary-endpoint factor. The exact action on the product keeps the
coefficient sum over all remainder coordinates (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSourceProductOperator_of_columnBounds
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (localColumn : Fin 2 → Fin 2 → Y) (remainderColumn : SourceRGRawSourceIndex → Y)
    {B : ℝ} (hB : 0 ≤ B) (hlocal : ∀ a b, ‖localColumn a b‖ ≤ B)
    (hrem : ∀ i, ‖remainderColumn i‖ ≤ B) :
    ∃ L : ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] Y,
      ‖L‖ ≤ 5 * B ∧ ∀ (γ : Fin 2 → Fin 2 → ℂ) (v : SourceRGRawSourceSpace),
        HasSum (fun i => v i • remainderColumn i)
          (L (γ, v) - ∑ a, ∑ b, γ a b • localColumn a b) := by
  obtain ⟨R, hR, hsum⟩ := sourceRGRawSourceSpace_exists_operator_of_columns remainderColumn hB hrem
  let S : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] Y :=
    { toFun := fun γ => ∑ a, ∑ b, γ a b • localColumn a b
      map_add' := by
        intro γ γ'
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c γ
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hS γ : ‖S γ‖ ≤ (4 * B) * ‖γ‖ := by
    calc
      _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖γ a b • localColumn a b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ _a : Fin 2, ∑ _b : Fin 2, ‖γ‖ * B := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        rw [norm_smul]
        exact mul_le_mul ((norm_le_pi_norm (γ a) b).trans (norm_le_pi_norm γ a))
          (hlocal a b) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let T := S.mkContinuous (4 * B) hS
  let L := T.coprod R
  have hL : ‖L‖ ≤ 5 * B := by
    apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
    intro x
    change ‖T x.1 + R x.2‖ ≤ 5 * B * ‖x‖
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (4 * B) * ‖x‖ + B * ‖x‖ := by
        apply add_le_add
        · exact (hS x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity))
        · exact (R.le_opNorm x.2).trans (mul_le_mul hR (norm_snd_le x) (norm_nonneg _) hB)
      _ = _ := by ring
  refine ⟨L, hL, fun γ v => ?_⟩
  change HasSum (fun i => v i • remainderColumn i) ((S γ + R v) - S γ)
  rw [add_sub_cancel_left]
  exact hsum v

end TiltedIsing.Impl.RG
