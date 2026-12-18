-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryWeightDilation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftTorusMoment
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor

/-! # Moments of the fully projected signed lift -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The second displacement moment can be priced by the signed,
fermion-projected torus coefficient at each pin. The bound uses the actual
averaged plane lift, including every minimizing image and every collision. -/
theorem finiteWindowLift_displacementSq_le_of_projectedTorusMass
    {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (hf : Even f)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o i j : Slots f q) (M : ℝ≥0∞)
    (hMass : ∀ l : Slots f q,
      letI : Fact (0 < w.L) := ⟨w.pos⟩
      (∫⁻ x, referenceUV_torusSteinerWeight w.L 0 x ∂(lift w r η β l).torus.variation) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (‖x i - x j‖^2) ∂(lift w r η β o).plane.variation) ≤
      ENNReal.ofReal ((4 * (f + q : ℝ)^2)^2) * M := by
  classical
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let μ (l : Slots f q) := (lift w r η β l).torus
  let A (l : Slots f q) := (treeLift w.L l (μ l)).map (referenceUV_reanchor o)
  let W (x : Pos f q) := ENNReal.ofReal (‖x i - x j‖^2)
  let B := ENNReal.ofReal ((4 * (f + q : ℝ)^2)^2) * M
  have hWrap (l : Slots f q) : referenceUV_wrappedCoefficientReanchor w.L l (μ l) = μ l := by
    simp only [μ,lift,referenceUV_symmetrizeCoefficient,
      referenceUV_wrappedCoefficientReanchor_smul,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    rw [referenceUV_wrappedMeasure_map_permutations w.L l p t,
      referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf]
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hReanchor : W ∘ referenceUV_reanchor o = W := by
    funext x
    change ENNReal.ofReal (‖(x i - x o) - (x j - x o)‖^2) = W x
    rw [sub_sub_sub_cancel_right]
  have hA (l : Slots f q) : (∫⁻ x, W x ∂(A l).variation) ≤ B := by
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map hW (referenceUV_reanchor_measurable o)]
    change (∫⁻ x, (W ∘ referenceUV_reanchor o) x ∂(treeLift w.L l (μ l)).variation) ≤ _
    rw [hReanchor]
    have h := finiteWindowTreeLift_displacementSq_le_of_torusMass w.L l i j (μ l)
    rw [hWrap] at h
    exact h.trans (mul_le_mul' le_rfl (hMass l))
  have hn : f+q ≠ 0 := by
    rcases o with l | l
    · exact (Nat.add_pos_left (Nat.zero_lt_of_lt l.isLt) _).ne'
    · exact (Nat.add_pos_right _ (Nat.zero_lt_of_lt l.isLt)).ne'
  have hnC : ((f+q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β o,
    VectorMeasure.variation_smul,lintegral_smul_measure]
  change ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ * (∫⁻ x, W x ∂(∑ l, A l).variation) ≤ B
  have hInv : ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ = ((f+q : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [enorm_inv hnC,enorm_eq_nnnorm,Complex.nnnorm_natCast,ENNReal.coe_natCast, ENNReal.coe_inv]
  rw [hInv]
  calc
    _ ≤ ((f+q : ℕ) : ℝ≥0∞)⁻¹ * ∑ l : Slots f q, (∫⁻ x, W x ∂(A l).variation) :=
      mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le _ _ _)
    _ ≤ ((f+q : ℕ) : ℝ≥0∞)⁻¹ * ∑ _ : Slots f q, B :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => hA l)
    _ = B := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Slots,nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _), one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
