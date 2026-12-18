-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Rooted summation with a sampled replacement leg

After paying for the Taylor moment and the spatial weight, a replacement
can introduce the pinned generator. A column mass bound for the sampler
controls this contribution with the same input activity bound as the
contribution from the legs that already contained the pin.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

/-- On a finite additive group the two masses of a translation-invariant
kernel agree, since reversing and shifting a difference permutes the sites. -/
theorem sum_sub_kernel_column_eq_row {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (x y : G) :
    (∑ a, f (y - a)) = ∑ j, f (j - x) := by
  calc
    (∑ a, f (y - a)) = ∑ a, f a :=
      Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight y)) _ _ (fun a => by
        simp [sub_eq_neg_add])
    _ = ∑ j, f (j - x) :=
      (Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)).symm

/-- A sum of localized terms pinned at one output generator costs a row
mass if the pin survives from the input and a column mass if the sampler
supplies it. The anchor is a member of the input support. -/
theorem sum_pinned_replacement_le {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (support : I → Finset G) (anchor : I → G)
    (ha : ∀ i, anchor i ∈ support i) (activity : I → ℝ) (hact : ∀ i, 0 ≤ activity i)
    (cost : I → G → ℝ) (column : G → G → ℝ)
    {δ R C : ℝ} (hR : 0 ≤ R) (hcol : ∀ a g, 0 ≤ column a g)
    (hinput : ∀ g, (∑ i ∈ Finset.univ.filter (fun i => g ∈ support i), activity i) ≤ δ)
    (hrow : ∀ i, (∑ j, cost i j) ≤ activity i * R)
    (hpoint : ∀ i g, cost i g ≤ activity i * column (anchor i) g)
    (hcolumn : ∀ g, (∑ a, column a g) ≤ C) (g : G) :
    (∑ i, ∑ j, if g ∈ support i ∨ j = g then cost i j else 0) ≤ δ * (R + C) := by
  classical
  have hδ : 0 ≤ δ := (Finset.sum_nonneg fun i _ => hact i).trans (hinput g)
  have hpin (i : I) :
      (∑ j, if g ∈ support i ∨ j = g then cost i j else 0) ≤
        (if g ∈ support i then activity i * R else 0) +
        (if g ∈ support i then 0 else activity i * column (anchor i) g) := by
    by_cases h : g ∈ support i
    · simpa only [h, true_or, ite_true, add_zero] using hrow i
    · simp only [h, false_or, ite_false, zero_add]
      rw [Finset.sum_eq_single g]
      · simpa only [ite_true] using hpoint i g
      · intro j _ hj
        exact if_neg hj
      · simp
  have hsurvive :
      (∑ i, if g ∈ support i then activity i * R else 0) ≤ δ * R := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hinput g) hR
  have hreplace :
      (∑ i, if g ∈ support i then 0 else activity i * column (anchor i) g) ≤ δ * C := by
    calc
      _ ≤ ∑ i, activity i * column (anchor i) g :=
        Finset.sum_le_sum fun i _ => by
          split_ifs <;> first | exact mul_nonneg (hact i) (hcol _ _) | exact le_rfl
      _ = ∑ a, (∑ i ∈ Finset.univ.filter (fun i => anchor i = a), activity i) * column a g := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := anchor) (s := (Finset.univ : Finset I))
          (t := (Finset.univ : Finset G)) (fun _ _ => Finset.mem_univ _)
          (fun i => activity i * column (anchor i) g)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ ≤ ∑ a, δ * column a g := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (hcol _ _)
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hact i)).trans (hinput a)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ ha i⟩
      _ ≤ δ * C := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcolumn g) hδ
  calc
    _ ≤ ∑ i, ((if g ∈ support i then activity i * R else 0) +
          (if g ∈ support i then 0 else activity i * column (anchor i) g)) :=
      Finset.sum_le_sum fun i _ => hpin i
    _ ≤ δ * (R + C) := by
      rw [Finset.sum_add_distrib, mul_add]
      exact add_le_add hsurvive hreplace

end TiltedIsing.Impl.Reference.SiteCluster
