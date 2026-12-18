-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSteinerVariation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # The finite pin average preserves the Steiner price -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open MeasureTheory
open scoped ENNReal

/-- The dilated plane coefficient inherits the common torus price on
every pin. The pin average and all tied image assignments are included
in the signed coefficient. -/
theorem finiteWindowLift_auxiliarySteinerMass_le_of_torusMass
    {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (hf : Even f)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (s T κ : ℝ) [Fact (0 < T)] (hs : 0 < s) (hκ : 0 < κ) (M : ℝ≥0∞)
    (hMass : letI : Fact (0 < s * w.L) := ⟨mul_pos hs w.pos⟩
      ∀ j : Slots f q, (∫⁻ x, referenceUV_torusSteinerWeight (s * w.L) κ (s • x)
        ∂(lift w r η β j).torus.variation) ≤ M) :
    (∫⁻ x, referenceUV_torusSteinerWeight T (κ / 8) x
      ∂((lift w r η β o).plane.map fun y => s • y).variation) ≤
      ENNReal.ofReal (2 + 12288 / κ^4) * M := by
  classical
  let : Nonempty (Slots f q) := ⟨o⟩
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let : Fact (0 < s * w.L) := ⟨mul_pos hs w.pos⟩
  let μ (j : Slots f q) := (lift w r η β j).torus
  let A (j : Slots f q) := (treeLift w.L j (μ j)).map (referenceUV_reanchor o)
  let F (x : Pos f q) := referencePlanar_steinerWeight (κ / 8) (s • x)
  have hF : Measurable F := (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
  have hA (j : Slots f q) : (∫⁻ x, F x ∂(A j).variation) ≤
      ENNReal.ofReal (2 + 12288 / κ^4) * M := by
    have hWrap : referenceUV_wrappedCoefficientReanchor w.L j (μ j) = μ j := by
      simp only [μ,lift,referenceUV_symmetrizeCoefficient,
        referenceUV_wrappedCoefficientReanchor_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      rw [referenceUV_wrappedMeasure_map_permutations w.L j p t,
        referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf]
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map hF (referenceUV_reanchor_measurable o)]
    have h := finiteWindowTreeLift_dilatedSteinerVariation_le w.L s hs j o (μ j) κ hκ
    rw [hWrap] at h
    exact h.trans (mul_le_mul' le_rfl (hMass j))
  have hn : f+q ≠ 0 := by
    rcases o with i | i
    · exact (Nat.add_pos_left (Nat.zero_lt_of_lt i.isLt) _).ne'
    · exact (Nat.add_pos_right _ (Nat.zero_lt_of_lt i.isLt)).ne'
  have hnC : ((f+q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hInv : ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ = ((f+q : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [enorm_inv hnC,enorm_eq_nnnorm,Complex.nnnorm_natCast,ENNReal.coe_natCast]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable _ _) (measurable_const_smul s)]
  refine (lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar T _ (by positivity)
    (s • x)).trans ?_
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β o, VectorMeasure.variation_smul,
    lintegral_smul_measure]
  change ‖(((f+q : ℕ) : ℂ)⁻¹)‖ₑ * (∫⁻ x, F x ∂(∑ j, A j).variation) ≤ _
  rw [hInv]
  refine (mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le Finset.univ A F)).trans ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hA j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Slots, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _), one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
