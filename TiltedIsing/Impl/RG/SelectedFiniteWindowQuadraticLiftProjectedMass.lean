-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftPermutation
public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import Mathlib.Tactic

/-! # Quadratic lift moments from the projected torus coefficient -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem quadraticWrap_projected_id (w : Window) (r : ℕ)
    (β : Fin 2 → Bool × Bool) (o : Slots 2 0) :
    let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β o).torus
    referenceUV_wrappedCoefficientReanchor w.L o μ = μ := by
  classical
  let : Fact (0 < w.L) := ⟨w.pos⟩
  simp only [lift, referenceUV_symmetrizeCoefficient,
    referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations w.L o p t,
    referenceUV_wrappedCoefficientReanchor_comp_of_even w.L even_two]

/-- The quadratic lift keeps the moment budget of the actual projected,
signed torus coefficient. The comparison allows collisions and all
minimizers of the image cost. -/
theorem quadraticWindowLift_displacementMass_le_of_projected (w : Window) (r : ℕ)
    (hL : 1 ≤ w.L) (β : Fin 2 → Bool × Bool) (j : Slots 2 0) (M : ℝ≥0∞)
    (hM : ∀ o : Slots 2 0,
      (∫⁻ x, 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus w.L
        (x (.inl 1) - x (.inl 0))‖^2) ∂(lift w r
        (Fin.elim0 : Fin 0 → Bool) β o).torus.variation) ≤ M) :
    (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((lift w r
      (Fin.elim0 : Fin 0 → Bool) β j).plane.map
        (fun x => x (.inl 1) - x (.inl 0))).variation) ≤ M := by
  classical
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
  let v (z : ℝ × ℝ) := 1 + ENNReal.ofReal (‖z‖^2)
  let μ (o : Slots 2 0) := (lift w r (Fin.elim0 : Fin 0 → Bool) β o).torus
  let τ (o : Slots 2 0) := (treeLift w.L o (μ o)).map d
  have hd : Measurable d := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hReanchor : d ∘ referenceUV_reanchor j = d := by
    funext x
    change (x (.inl 1) - x j) - (x (.inl 0) - x j) = x (.inl 1) - x (.inl 0)
    abel
  have hSum : ((lift w r Fin.elim0 β j).plane.map d) =
      (2 : ℂ)⁻¹ • ∑ o : Slots 2 0, τ o := by
    rw [quadraticWindowLift_plane_eq_lift_wrapped w r hL β j, VectorMeasure.map_smul, vmap_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [vmap_map _ (referenceUV_reanchor_measurable j) hd, hReanchor]
  have hPin (o : Slots 2 0) : (∫⁻ z, v z ∂(τ o).variation) ≤ M := by
    have h := quadraticWindowTreeLift_displacementMass_le w.L w.pos o (μ o)
    dsimp only at h
    rw [quadraticWrap_projected_id w r β o] at h
    exact h.trans (hM o)
  change (∫⁻ z, v z ∂((lift w r Fin.elim0 β j).plane.map d).variation) ≤ M
  rw [hSum, VectorMeasure.variation_smul, lintegral_smul_measure]
  calc
    _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * ∑ o : Slots 2 0, (∫⁻ z, v z ∂(τ o).variation) :=
      mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le _ _ _)
    _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * ∑ _ : Slots 2 0, M :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun o _ => hPin o)
    _ = M := by
      have hTwo : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Slots 2 0) = 2 by simp [Slots],
        nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, enorm_inv, hTwo,
        ENNReal.inv_mul_cancel (by positivity : (2 : ℝ≥0∞) ≠ 0) (by finiteness), one_mul] <;> norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
