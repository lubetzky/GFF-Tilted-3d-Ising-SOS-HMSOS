-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSpatialExternal
public import TiltedIsing.Impl.RG.FirstTreesPatchExternalVectors
import Mathlib.Tactic

/-! # Actual convolution norms pay the traversal-leg weight

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The traversal uses sqrt(1+Euclidean distance),
whereas the convolution norm uses sqrt(Euclidean distance).
Their difference costs at most exp(b) per leg. No supremum norm on
the lattice replaces the Euclidean norm in this comparison.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The harmless one in the traversal edge cost costs at most exp(b). -/
theorem firstTreeOccurrenceLeg_weight_le (x y : FieldOccurrence)
    (b : ℝ) (hb : 0 ≤ b) :
    Real.exp (b*occurrenceEdgeCost x y) ≤
      Real.exp b * firstIntegrationSpatialWeight b (x.2-y.2) := by
  let r := momentumNorm (((x.2.1-y.2.1 : ℤ) : ℝ),((x.2.2-y.2.2 : ℤ) : ℝ))
  have hr : 0 ≤ r := momentumNorm_nonneg _
  have hedge : occurrenceEdgeCost x y = Real.sqrt (1+r) := by
    rfl
  have hs : Real.sqrt (1+r) ≤ 1+Real.sqrt r := by
    have h₁ := Real.sq_sqrt hr
    have h₂ := Real.sq_sqrt (by positivity : 0 ≤ 1+r)
    have h₃ := Real.sqrt_nonneg r
    have h₄ := Real.sqrt_nonneg (1+r)
    nlinarith
  rw [hedge,firstIntegrationSpatialWeight,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hs hb
  simpa only [r,Prod.fst_sub,Prod.snd_sub,mul_add,mul_one,Int.cast_sub] using h

/-- Every finite output window obeys the same weighted convolution
bound, with no dependence on its volume or on the input centre. -/
theorem firstTreeFiniteConvolution_weighted_sum_le {d : ℕ}
    (f : (ℤ × ℤ) → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hs : Summable (fun x => firstIntegrationSpatialWeight b x*‖f x‖))
    (output : Fin d → FieldOccurrence) (hinj : Function.Injective (fun j => (output j).2))
    (centre : FieldOccurrence) :
    (∑ j : Fin d, ‖f (centre.2-(output j).2)‖ *
      Real.exp (b*occurrenceEdgeCost centre (output j))) ≤
        Real.exp b * firstIntegrationExternalWeightedL1 b f := by
  let p := fun j => centre.2-(output j).2
  have hp : Function.Injective p := fun i j h => hinj (sub_right_injective h)
  calc
    _ ≤ ∑ j : Fin d, Real.exp b *
        (firstIntegrationSpatialWeight b (p j)*‖f (p j)‖) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul_of_nonneg_left
        (firstTreeOccurrenceLeg_weight_le centre (output j) b hb) (norm_nonneg (f (p j)))
      simpa only [p,mul_comm,mul_left_comm,mul_assoc] using h
    _ = Real.exp b * ∑ x ∈ Finset.univ.image p,
        firstIntegrationSpatialWeight b x*‖f x‖ := by
      rw [Finset.mul_sum,Finset.sum_image (fun i _ j _ h => hp h)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun x _ => by unfold firstIntegrationSpatialWeight; positivity))
      (Real.exp_pos b).le

/-- A marked external leg can be summed in its input centre at a fixed
output root, using exactly the same infinite convolution norm. This is
the translation sum needed to pass from input rooting to output rooting. -/
theorem firstTreeMarkedConvolution_summable (f : (ℤ × ℤ) → ℂ)
    (b : ℝ) (hb : 0 ≤ b)
    (hs : Summable (fun x => firstIntegrationSpatialWeight b x*‖f x‖))
    (label : Fin 4) (root : FieldOccurrence) :
    Summable (fun x : ℤ × ℤ => ‖f (x-root.2)‖ *
      Real.exp (b*occurrenceEdgeCost (label,x) root)) := by
  have hp := hs.comp_injective (show Function.Injective (fun x : ℤ × ℤ => x-root.2)
    from sub_left_injective)
  apply (hp.mul_left (Real.exp b)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  intro x
  have h := mul_le_mul_of_nonneg_left
    (firstTreeOccurrenceLeg_weight_le (label,x) root b hb) (norm_nonneg (f (x-root.2)))
  simpa only [Function.comp_apply,mul_comm,mul_left_comm,mul_assoc] using h

/-- The single marked translation is bounded independently of the
root's position and flavor. -/
theorem firstTreeMarkedConvolution_tsum_le (f : (ℤ × ℤ) → ℂ)
    (b : ℝ) (hb : 0 ≤ b)
    (hs : Summable (fun x => firstIntegrationSpatialWeight b x*‖f x‖))
    (label : Fin 4) (root : FieldOccurrence) :
    (∑' x : ℤ × ℤ, ‖f (x-root.2)‖ *
      Real.exp (b*occurrenceEdgeCost (label,x) root)) ≤
        Real.exp b * firstIntegrationExternalWeightedL1 b f := by
  have hp := hs.comp_injective (show Function.Injective (fun x : ℤ × ℤ => x-root.2)
    from sub_left_injective)
  calc
    _ ≤ ∑' x : ℤ × ℤ, Real.exp b *
        (firstIntegrationSpatialWeight b (x-root.2)*‖f (x-root.2)‖) := by
      apply Summable.tsum_le_tsum _
        (firstTreeMarkedConvolution_summable f b hb hs label root) (hp.mul_left _)
      intro x
      have h := mul_le_mul_of_nonneg_left
        (firstTreeOccurrenceLeg_weight_le (label,x) root b hb) (norm_nonneg (f (x-root.2)))
      simpa only [Function.comp_apply,mul_comm,mul_left_comm,mul_assoc] using h
    _ = _ := by
      rw [tsum_mul_left]
      congr 1
      exact (Equiv.subRight root.2).tsum_eq
        (fun x => firstIntegrationSpatialWeight b x*‖f x‖)

end TiltedIsing.Impl.RG
