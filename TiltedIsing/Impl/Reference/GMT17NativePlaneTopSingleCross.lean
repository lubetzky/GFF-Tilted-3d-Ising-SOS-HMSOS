-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import Mathlib.Tactic

/-! # Inversion of a parity-weighted single cross line

At fixed slot choices the only dependence of the external phases on
the second plaquette's translation is through its parity class. A
single translated cross line sums to zero against every such weight.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- A parity-dependent weight is bounded by its four values, so
the translated single-cross term is absolutely summable. -/
theorem planeTopSingleCross_norm_summable (d : Position) (c : Position → ℂ) :
    Summable (fun x : Position => ‖c (x.1 % 2, x.2 % 2) * planeTopPhysicalLine (d - x)‖) := by
  let E := (Equiv.neg Position).trans (Equiv.addLeft d)
  have h := (E.summable_iff (f := fun x => ‖planeTopPhysicalLine x‖)).mpr
    planeTopPhysicalLine_norm_summable
  have hshift : Summable (fun x : Position => ‖planeTopPhysicalLine (d - x)‖) := by
    change Summable (fun x : Position => ‖planeTopPhysicalLine (d + -x)‖) at h
    simpa only [sub_eq_add_neg] using h
  let M := ‖c (0, 0)‖ + ‖c (0, 1)‖ + ‖c (1, 0)‖ + ‖c (1, 1)‖
  refine (hshift.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
  have h₂ : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    rw [h₁, h₂] <;> dsimp only [M] <;>
    linarith [norm_nonneg (c (0, 0)), norm_nonneg (c (0, 1)), norm_nonneg (c (1, 0)),
      norm_nonneg (c (1, 1))]

/-- Inverting the relative translation about the cross displacement
preserves the two coordinate parities and reverses the physical line. -/
theorem planeTopSingleCross_tsum_eq_zero (d : Position) (c : Position → ℂ) :
    (∑' x : Position, c (x.1 % 2, x.2 % 2) * planeTopPhysicalLine (d - x)) = 0 := by
  let f (x : Position) := c (x.1 % 2, x.2 % 2) * planeTopPhysicalLine (d - x)
  let E : Position ≃ Position :=
    { toFun := fun x => d + d - x
      invFun := fun x => d + d - x
      left_inv := fun _ => sub_sub_cancel _ _
      right_inv := fun _ => sub_sub_cancel _ _ }
  have hE (x : Position) : f (E x) = -f x := by
    change f (d + d - x) = -f x
    have hp₁ : (d + d - x).1 % 2 = x.1 % 2 := by
      simp only [Prod.fst_sub, Prod.fst_add]
      omega
    have hp₂ : (d + d - x).2 % 2 = x.2 % 2 := by
      simp only [Prod.snd_sub, Prod.snd_add]
      omega
    have hd : d - (d + d - x) = -(d - x) := by abel
    simp only [f, hp₁, hp₂, hd, planeTopPhysicalLine_neg, mul_neg]
  have h := E.tsum_eq f
  have he : (∑' x, f (E x)) = -(∑' x, f x) := by
    rw [← tsum_neg]
    exact tsum_congr hE
  change (∑' x, f (E x)) = ∑' x, f x at h
  rw [he] at h
  change (∑' x, f x) = 0
  linear_combination -h / 2

/-- The convergent parity-weighted single-cross term has sum zero. -/
theorem planeTopSingleCross_hasSum_zero (d : Position) (c : Position → ℂ) :
    HasSum (fun x : Position => c (x.1 % 2, x.2 % 2) * planeTopPhysicalLine (d - x)) 0 := by
  rw [← planeTopSingleCross_tsum_eq_zero d c]
  exact (planeTopSingleCross_norm_summable d c).of_norm.hasSum

end TiltedIsing.Impl.Reference.GMT17Native
