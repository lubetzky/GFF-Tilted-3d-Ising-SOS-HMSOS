-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Rooting at an actual external occurrence

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Membership of the anchor in the actual output support
is bounded by marking an external slot which realizes it. The marked
convolution leg is evaluated at the anchor, while all other legs are
summed with their ordinary weighted norms.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Exact factorization of a product sum with one slot fixed at the root. -/
theorem firstTreeMarkedProductSum {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ}
    (g : Fin t → A → ℝ) (root : A) (i : Fin t) :
    (∑ f : Fin t → A, if f i = root then ∏ j, g j (f j) else 0) =
      g i root * ∏ j ∈ Finset.univ.erase i, ∑ y, g j y := by
  let h : Fin t → A → ℝ := fun j y => if j = i then if y = root then g j y else 0 else g j y
  have he (f : Fin t → A) : (∏ j, h j (f j)) =
      if f i = root then ∏ j, g j (f j) else 0 := by
    by_cases hf : f i = root
    · simp only [hf,ite_true]
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j; simp [h,hf]
      · simp [h,hji]
    · rw [if_neg hf]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [h,hf]
  simp_rw [← he]
  rw [← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [h]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [h,(Finset.mem_erase.mp hj).1]

/-- Rooting an actual output set costs a sum over its possible realizing
slots. Repeated output positions cause only an overcount. -/
theorem firstTreeRootedProductSum_le {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ}
    (g : Fin t → A → ℝ) (hg : ∀ i x, 0 ≤ g i x) (root : A) :
    (∑ f : Fin t → A, if root ∈ Finset.univ.image f then ∏ j, g j (f j) else 0) ≤
      ∑ i : Fin t, g i root * ∏ j ∈ Finset.univ.erase i, ∑ y, g j y := by
  calc
    _ ≤ ∑ f : Fin t → A, ∑ i : Fin t, if f i = root then ∏ j, g j (f j) else 0 := by
      apply Finset.sum_le_sum
      intro f hf
      have hnonneg (i : Fin t) : 0 ≤ if f i = root then ∏ j, g j (f j) else 0 := by
        split_ifs <;> first | exact Finset.prod_nonneg (fun j hj => hg j _) | exact le_rfl
      by_cases hroot : root ∈ Finset.univ.image f
      · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hroot
        rw [if_pos hroot]
        simpa only [he,ite_true] using (Finset.single_le_sum (fun i hi => hnonneg i) (Finset.mem_univ i))
      · rw [if_neg hroot]
        exact Finset.sum_nonneg (fun i hi => hnonneg i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact firstTreeMarkedProductSum g root i

/-- The rooted exterior-word norm keeps its actual output anchor before
passing to independent convolution norms. There is one marked external
leg; every unmarked leg is summed with its usual weighted norm. -/
theorem firstTreeExternalWord_rooted_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (root : Fin (2*d))
    (W : Finset (Fin (2*d)) → ℝ) (hW : ∀ U, 0 ≤ W U)
    (h : Fin t → Fin (2*d) → ℝ) (hh : ∀ i x, 0 ≤ h i x)
    (B : ℝ) (hB : 0 ≤ B)
    (hcover : ∀ f : Fin t → Fin (2*d), W (Finset.univ.image f) ≤ B*∏ i, h i (f i)) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ * W U else 0) ≤
      B * ∑ i : Fin t, (‖e i root‖*h i root) *
        ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖*h j y := by
  have hw (U : Finset (Fin (2*d))) : 0 ≤ if root ∈ U then W U else 0 := by
    split_ifs <;> first | exact hW _ | exact le_rfl
  have hb := firstTreeExternalWord_weighted_bound e
    (fun U => if root ∈ U then W U else 0) hw
  simp only [mul_ite,mul_zero] at hb
  apply hb.trans
  calc
    _ ≤ ∑ f : Fin t → Fin (2*d),
        if root ∈ Finset.univ.image f then B*∏ i, (‖e i (f i)‖*h i (f i)) else 0 := by
      apply Finset.sum_le_sum
      intro f hf
      split_ifs
      · have hle := mul_le_mul_of_nonneg_left (hcover f)
          (Finset.prod_nonneg (s := Finset.univ) (fun i hi => norm_nonneg (e i (f i))))
        simpa only [Finset.prod_mul_distrib,mul_left_comm,mul_assoc] using hle
      · exact le_rfl
    _ = B * ∑ f : Fin t → Fin (2*d),
        if root ∈ Finset.univ.image f then ∏ i, (‖e i (f i)‖*h i (f i)) else 0 := by
      simp only [Finset.mul_sum,mul_ite,mul_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstTreeRootedProductSum_le
      (fun i y => ‖e i y‖*h i y) (fun i y => mul_nonneg (norm_nonneg _) (hh i y)) root) hB

end TiltedIsing.Impl.RG
