-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementFieldBound
import Mathlib.Tactic

/-! # Spatial cost of the exact lattice remainders -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

theorem fieldMass_add_le (F G : PlaneField) : fieldMass (F + G) ≤ fieldMass F + fieldMass G := by
  classical
  let S := F.support ∪ G.support
  have hsum (H : PlaneField) (hH : H.support ⊆ S) :
      fieldMass H = ∑ a ∈ S, ‖H a‖ := by
    unfold fieldMass
    exact Finsupp.sum_of_support_subset _ hH _ (fun _ _ => norm_zero)
  rw [hsum _ Finsupp.support_add, hsum F Finset.subset_union_left, hsum G Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_add_le (F a) (G a)

@[simp] theorem fieldMass_neg (F : PlaneField) : fieldMass (-F) = fieldMass F := by
  simp only [fieldMass, Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, norm_neg]

theorem fieldMass_sub_le (F G : PlaneField) : fieldMass (F - G) ≤ fieldMass F + fieldMass G := by
  simpa only [sub_eq_add_neg, fieldMass_neg] using fieldMass_add_le F (-G)

@[simp] theorem fieldMass_smul (c : ℂ) (F : PlaneField) : fieldMass (c • F) = ‖c‖ * fieldMass F := by
  classical
  unfold fieldMass
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => norm_zero)]
  simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

private theorem fieldMass_gradient_le (x e : Position) (c : Fin 4) :
    fieldMass (planeFieldGradient x e c) ≤ 1 := by
  rw [planeFieldGradient, fieldMass_smul]
  have h := fieldMass_sub_le (planeFieldAt (x + e, c)) (planeFieldAt (x - e, c))
  simp only [fieldMass_planeFieldAt] at h
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hhalf, planeFieldDifference]
  linarith

private theorem fieldMass_quadraticRemainder_le (x y : Position) (c : Fin 4) :
    fieldMass (planeFieldQuadraticRemainder x y c) ≤ 2 + 2 * ‖realPosition (y - x)‖ := by
  let u := realPosition (y - x)
  have h₁ : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h₂ : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hg (e : Position) (r : ℤ) :
      fieldMass ((r : ℂ) • planeFieldGradient x e c) ≤ |(r : ℝ)| := by
    rw [fieldMass_smul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (fieldMass_gradient_le x e c) (abs_nonneg (r : ℝ))
  unfold planeFieldQuadraticRemainder planeFieldJet
  refine (fieldMass_sub_le _ _).trans ?_
  rw [fieldMass_planeFieldAt]
  refine (add_le_add le_rfl (fieldMass_add_le _ _)).trans ?_
  have hh := (fieldMass_add_le (planeFieldAt (x, c))
      (((y - x).1 : ℂ) • planeFieldGradient x e₁ c)).trans
    (add_le_add le_rfl (hg e₁ (y - x).1))
  rw [fieldMass_planeFieldAt] at hh
  have ht := add_le_add hh (hg e₂ (y - x).2)
  change _ ≤ (1 + |u.1|) + |u.2| at ht
  exact (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) ht).trans (by linarith)

/-- The resolved quadratic remainder in (6.10), p. 48, costs at most
one displacement moment of the incoming two-leg word. -/
theorem fieldMass_quadraticRemainderWord_le (w : Fin 2 → Leg) (i : Fin 2) :
    fieldMass (quadraticRemainderWord w i) ≤
      2 + 2 * dist (realPosition (w 0).1) (realPosition (w 1).1) := by
  fin_cases i
  · change fieldMass (planeFieldAt (w 0)) ≤ _
    rw [fieldMass_planeFieldAt]
    linarith [dist_nonneg (x := realPosition (w 0).1) (y := realPosition (w 1).1)]
  · change fieldMass (planeFieldQuadraticRemainder (w 0).1 (w 1).1 (w 1).2) ≤ _
    rw [dist_comm, ← norm_realPosition_sub]
    exact fieldMass_quadraticRemainder_le (w 0).1 (w 1).1 (w 1).2

private theorem fieldMass_point_sub_le (a b : Leg) :
    fieldMass (planeFieldAt a - planeFieldAt b) ≤ 2 := by
  simpa only [fieldMass_planeFieldAt, one_add_one_eq_two] using
    fieldMass_sub_le (planeFieldAt a) (planeFieldAt b)

/-- Every field in the three exact quartic terms of (6.55), p. 56,
has mass at most two. -/
theorem fieldMass_quarticRemainderWords_le (w : Fin 4 → Leg) (i : Fin 3) (t : Fin 4) :
    fieldMass (quarticRemainderWords w i t) ≤ 2 := by
  fin_cases i <;> fin_cases t <;>
    norm_num [quarticRemainderWords, fieldMass_point_sub_le]

end TiltedIsing.Impl.Reference.GMT17Printed
