-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # Composition of the fermion character under two changes of pin

A common image shift of all the output positions contributes the
character raised to the fermion degree. This is one in every even
sector, so two changes of chart have the same sign as the direct one.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

theorem referenceUV_wrapReanchor_wrapReanchor {I : Type*}
    (L : ℝ) [Fact (0 < L)] (j k : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapReanchor L k (referenceUV_wrapReanchor L j x) =
      referenceUV_wrapReanchor L k x := by
  suffices h : referenceUV_relativeTorusPositions L k (referenceUV_wrapReanchor L j x) =
      referenceUV_relativeTorusPositions L k x by
    exact congrArg (fun y => referenceUV_squareCellLift L ∘ y) h
  have he : referenceUV_wrapReanchor L j x =
      fun i => x i + -x j + referenceUV_imageDisplacement L (referenceUV_wrapImages L j x i) := by
    funext i
    exact (referenceUV_wrapReanchor_apply_eq_add_image L j x i).trans (by rfl)
  rw [he, referenceUV_relativeTorusPositions_add_images]

private theorem imageDisplacement_add (L : ℝ) (a b : ℤ × ℤ) :
    referenceUV_imageDisplacement L (a+b) =
      referenceUV_imageDisplacement L a + referenceUV_imageDisplacement L b := by
  apply Prod.ext <;>
    simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add]

private theorem imageDisplacement_sub (L : ℝ) (a b : ℤ × ℤ) :
    referenceUV_imageDisplacement L (a-b) =
      referenceUV_imageDisplacement L a - referenceUV_imageDisplacement L b := by
  apply Prod.ext <;>
    simp only [referenceUV_imageDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, mul_sub]

private theorem imageDisplacement_injective (L : ℝ) [hL : Fact (0 < L)] :
    Function.Injective (referenceUV_imageDisplacement L) := by
  intro a b h
  apply Prod.ext
  · exact_mod_cast (mul_left_cancel₀ hL.out.ne' (congrArg Prod.fst h) :
      (a.1 : ℝ) = (b.1 : ℝ))
  · exact_mod_cast (mul_left_cancel₀ hL.out.ne' (congrArg Prod.snd h) :
      (a.2 : ℝ) = (b.2 : ℝ))

private theorem wrapImages_wrapReanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j k i : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapImages L k x i =
      (referenceUV_wrapImages L j x i - referenceUV_wrapImages L j x k) +
        referenceUV_wrapImages L k (referenceUV_wrapReanchor L j x) i := by
  apply imageDisplacement_injective L
  rw [imageDisplacement_add, imageDisplacement_sub]
  have h₁ := referenceUV_wrapReanchor_apply_eq_add_image L j x i
  have h₂ := referenceUV_wrapReanchor_apply_eq_add_image L j x k
  have h₃ := referenceUV_wrapReanchor_apply_eq_add_image L k x i
  have h₄ := referenceUV_wrapReanchor_apply_eq_add_image L k (referenceUV_wrapReanchor L j x) i
  change referenceUV_wrapReanchor L j x i = _ + referenceUV_imageDisplacement L
    (referenceUV_wrapImages L j x i) at h₁
  change referenceUV_wrapReanchor L j x k = _ + referenceUV_imageDisplacement L
    (referenceUV_wrapImages L j x k) at h₂
  change referenceUV_wrapReanchor L k x i = _ + referenceUV_imageDisplacement L
    (referenceUV_wrapImages L k x i) at h₃
  change referenceUV_wrapReanchor L k (referenceUV_wrapReanchor L j x) i = _ +
    referenceUV_imageDisplacement L (referenceUV_wrapImages L k (referenceUV_wrapReanchor L j x) i)
    at h₄
  rw [referenceUV_wrapReanchor_wrapReanchor] at h₄
  calc
    _ = referenceUV_wrapReanchor L k x i - (x i - x k) := by rw [h₃]; abel
    _ = _ := by rw [h₄, h₁, h₂]; abel

private theorem imageSign_add (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a+b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have h (u : ℤ × ℤ) : referenceDensityTorusImageSign u = (-1 : ℂ) ^ (u.1+u.2) := by
    rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
  simp only [h, Prod.fst_add, Prod.snd_add]
  rw [show a.1 + b.1 + (a.2+b.2) = (a.1+a.2)+(b.1+b.2) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private theorem imageSign_sub (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a-b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have h := imageSign_add (a-b) b
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, ← pow_two, referenceUV_imageSign_sq, mul_one]

/-- Common translation and changes of representatives preserve the
wrapped relative positions. -/
theorem referenceUV_wrapReanchor_add_images {I : Type*}
    (L : ℝ) [Fact (0 < L)] (j : I) (x : I → ℝ × ℝ)
    (t : ℝ × ℝ) (a : I → ℤ × ℤ) :
    referenceUV_wrapReanchor L j (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_wrapReanchor L j x :=
  congrArg (fun y => referenceUV_squareCellLift L ∘ y)
    (referenceUV_relativeTorusPositions_add_images L j x t a)

private theorem wrapImages_add_images {I : Type*}
    (L : ℝ) [Fact (0 < L)] (j i : I) (x : I → ℝ × ℝ)
    (t : ℝ × ℝ) (a : I → ℤ × ℤ) :
    referenceUV_wrapImages L j (fun i => x i + t + referenceUV_imageDisplacement L (a i)) i =
      referenceUV_wrapImages L j x i - (a i - a j) := by
  let y := fun i => x i + t + referenceUV_imageDisplacement L (a i)
  have hxy : referenceUV_wrapReanchor L j y = referenceUV_wrapReanchor L j x :=
    referenceUV_wrapReanchor_add_images L j x t a
  apply imageDisplacement_injective L
  rw [imageDisplacement_sub, imageDisplacement_sub]
  have hy := referenceUV_wrapReanchor_apply_eq_add_image L j y i
  have hx := referenceUV_wrapReanchor_apply_eq_add_image L j x i
  change referenceUV_wrapReanchor L j y i = _ +
    referenceUV_imageDisplacement L (referenceUV_wrapImages L j y i) at hy
  change referenceUV_wrapReanchor L j x i = _ +
    referenceUV_imageDisplacement L (referenceUV_wrapImages L j x i) at hx
  calc
    _ = referenceUV_wrapReanchor L j y i - (y i - y j) := by rw [hy]; abel
    _ = _ := by rw [hxy, hx]; unfold y; abel

/-- The sign of a wrapped test picks up precisely the fermion
image character. The anchor displacement cancels in even degree. -/
theorem referenceUV_wrapSign_add_images_of_even {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (hf : Even f) (j : Fin f ⊕ Fin q)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ) (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    referenceUV_liftSign
        (referenceUV_wrapImages L j (fun i => x i + t + referenceUV_imageDisplacement L (a i))) =
      referenceUV_liftSign a * referenceUV_liftSign (referenceUV_wrapImages L j x) := by
  unfold referenceUV_liftSign
  simp_rw [fun i => wrapImages_add_images L j i x t a, imageSign_sub]
  simp_rw [Finset.prod_mul_distrib]
  let c := referenceDensityTorusImageSign (a j)
  have hc : (∏ _ : Fin f, c) = 1 := by
    obtain ⟨m, hm⟩ := hf
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm, ← two_mul,
      pow_mul, c, referenceUV_imageSign_sq, one_pow]
  rw [show (∏ _ : Fin f, referenceDensityTorusImageSign (a j)) = 1 from hc, mul_one, mul_comm]

/-- The sign composes under two changes of pin in any even field
sector, with source images absent from the product. -/
theorem referenceUV_wrapSign_comp_of_even {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (hf : Even f) (j k : Fin f ⊕ Fin q) (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    referenceUV_liftSign (referenceUV_wrapImages L k x) =
      referenceUV_liftSign (referenceUV_wrapImages L j x) *
        referenceUV_liftSign (referenceUV_wrapImages L k (referenceUV_wrapReanchor L j x)) := by
  unfold referenceUV_liftSign
  rw [← Finset.prod_mul_distrib]
  simp_rw [fun i => wrapImages_wrapReanchor L j k i x, imageSign_add, imageSign_sub]
  let c := referenceDensityTorusImageSign (referenceUV_wrapImages L j x k)
  have hc : c^f = 1 := by
    obtain ⟨m, hm⟩ := hf
    rw [hm, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
  have hconst : (∏ _ : Fin f, c) = 1 := by simpa using hc
  calc
    _ = (∏ i : Fin f,
        referenceDensityTorusImageSign (referenceUV_wrapImages L j x (Sum.inl i)) *
        referenceDensityTorusImageSign
          (referenceUV_wrapImages L k (referenceUV_wrapReanchor L j x) (Sum.inl i))) *
        ∏ _ : Fin f, c := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun _ _ => mul_right_comm _ _ _)
    _ = _ := by rw [hconst, mul_one]

end TiltedIsing.Impl.RG
