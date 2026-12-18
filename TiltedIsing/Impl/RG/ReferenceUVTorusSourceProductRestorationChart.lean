-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Cancellation signs in a restored two-source product -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Merge the surviving positions of two words with one marked source
on each word. The ordering is the one used by the centered product. -/
@[expose] def referenceUV_mergeSourceProduct {G : Type*} {f₁ f₂ q₁ q₂ : ℕ}
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → G) (y : (Fin f₂ ⊕ Fin (q₂+1)) → G) :
    (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → G :=
  Sum.elim (Fin.addCases (x ∘ Sum.inl) (y ∘ Sum.inl))
    (Fin.addCases (fun i => x (.inr (Fin.castAdd 1 i))) (fun i => y (.inr (Fin.castAdd 1 i))))

private theorem imageDisplacement_add (L : ℝ) (a b : ℤ × ℤ) :
    referenceUV_imageDisplacement L (a+b) =
      referenceUV_imageDisplacement L a + referenceUV_imageDisplacement L b := by
  apply Prod.ext <;>
    simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add]

private theorem imageSign_add (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a+b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have h (u : ℤ × ℤ) : referenceDensityTorusImageSign u = (-1 : ℂ) ^ (u.1+u.2) := by
    rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
  simp only [h, Prod.fst_add, Prod.snd_add]
  rw [show a.1 + b.1 + (a.2+b.2) = (a.1+a.2)+(b.1+b.2) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private theorem liftSign_add_const {f q : ℕ} (hf : Even f)
    (a : Fin f ⊕ Fin q → ℤ × ℤ) (c : ℤ × ℤ) :
    referenceUV_liftSign (fun i => a i + c) = referenceUV_liftSign a := by
  unfold referenceUV_liftSign
  simp_rw [imageSign_add, Finset.prod_mul_distrib]
  have hc : referenceDensityTorusImageSign c ^ f = 1 := by
    obtain ⟨k,hk⟩ := hf
    rw [hk, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, mul_one]

private theorem liftSign_sq {f q : ℕ} (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    referenceUV_liftSign a ^ 2 = 1 := by
  unfold referenceUV_liftSign
  rw [← Finset.prod_pow]
  simp [referenceUV_imageSign_sq]

/-- Restore the two input charts with independent common translations
and then pin the surviving output. Modulo the compensating fermion
signs, the result depends only on the difference of the translations. -/
theorem referenceUV_sourceProductRestoration_chart
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (hf₁ : Even f₁) (hf₂ : Even f₂)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ)
    (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ)
    (a b : ReferenceUVSquareTorus L) :
    let d := referenceUV_squareCellLift L (b-a)
    let X := referenceUV_mergeSourceProduct x (fun i => y i + d)
    let Y := referenceUV_mergeSourceProduct
      (referenceUV_restoreLift L (a,x)) (referenceUV_restoreLift L (b,y))
    referenceUV_wrapReanchor L j Y = referenceUV_wrapReanchor L j X ∧
      referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y)) *
        referenceUV_liftSign (referenceUV_wrapImages L j Y) =
      referenceUV_liftSign (referenceUV_wrapImages L j X) := by
  intro d X Y
  let t := referenceUV_squareCellLift L a
  let s := referenceUV_squareCellLift L b
  let P := referenceUV_restoreLiftImages L (a,x)
  let Q := referenceUV_restoreLiftImages L (b,y)
  let c := referenceUV_liftImageIndex L (d+t) s
  let A := referenceUV_sourceProductImages P (fun i => Q i + c)
  have hquot : referenceUV_toSquareTorus L s = referenceUV_toSquareTorus L (d+t) := by
    have hadd : referenceUV_toSquareTorus L (d+t) =
        referenceUV_toSquareTorus L d + referenceUV_toSquareTorus L t :=
      Prod.ext (AddCircle.coe_add L d.1 t.1) (AddCircle.coe_add L d.2 t.2)
    rw [hadd]
    simp only [d, t, s, referenceUV_squareCellLift_quotient, sub_add_cancel]
  have hs : s = d+t+referenceUV_imageDisplacement L c :=
    referenceUV_add_image_of_quotient_eq L _ _ hquot
  have hl (i : Fin f₁ ⊕ Fin (q₁+1)) :
      referenceUV_restoreLift L (a,x) i = x i + t + referenceUV_imageDisplacement L (P i) :=
    referenceUV_restoreLift_apply_eq_add_image L (a,x) i
  have hr (i : Fin f₂ ⊕ Fin (q₂+1)) :
      referenceUV_restoreLift L (b,y) i = (y i+d) + t + referenceUV_imageDisplacement L (Q i + c) := by
    rw [referenceUV_restoreLift_apply_eq_add_image, show referenceUV_squareCellLift L b = s from rfl,
      hs, imageDisplacement_add]
    abel
  have he : Y = fun i => X i + t + referenceUV_imageDisplacement L (A i) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases
        (motive := fun i => Y (.inl i) = X (.inl i) + t + referenceUV_imageDisplacement L (A (.inl i))) ?_ ?_ i
      · intro k
        simpa [Y, X, A, referenceUV_mergeSourceProduct, referenceUV_sourceProductImages] using hl (.inl k)
      · intro k
        simpa [Y, X, A, referenceUV_mergeSourceProduct, referenceUV_sourceProductImages] using hr (.inl k)
    · refine Fin.addCases
        (motive := fun i => Y (.inr i) = X (.inr i) + t + referenceUV_imageDisplacement L (A (.inr i))) ?_ ?_ i
      · intro k
        simpa [Y, X, A, referenceUV_mergeSourceProduct, referenceUV_sourceProductImages] using
          hl (.inr (Fin.castAdd 1 k))
      · intro k
        simpa [Y, X, A, referenceUV_mergeSourceProduct, referenceUV_sourceProductImages] using
          hr (.inr (Fin.castAdd 1 k))
  have hA : referenceUV_liftSign A = referenceUV_liftSign P * referenceUV_liftSign Q := by
    unfold A
    rw [referenceUV_sourceProductImages_liftSign, liftSign_add_const hf₂]
  constructor
  · rw [he, referenceUV_wrapReanchor_add_images]
  · rw [he, referenceUV_wrapSign_add_images_of_even L (hf₁.add hf₂), hA]
    change referenceUV_liftSign P * referenceUV_liftSign Q *
      ((referenceUV_liftSign P * referenceUV_liftSign Q) *
        referenceUV_liftSign (referenceUV_wrapImages L j X)) = _
    rw [← mul_assoc, ← pow_two, mul_pow, liftSign_sq, liftSign_sq, one_mul, one_mul]

/-- Reanchoring the internally centered product leaves both the printed
positions and the wrap character of the uncentered surviving tuple. -/
theorem referenceUV_centerSourceProduct_wrap
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)]
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ)
    (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) (d : ℝ × ℝ) :
    let X := referenceUV_mergeSourceProduct x (fun i => y i+d)
    referenceUV_wrapReanchor L j (referenceUV_restoreSourceProduct j (x,y,d)) =
      referenceUV_wrapReanchor L j X ∧
    referenceUV_wrapImages L j (referenceUV_restoreSourceProduct j (x,y,d)) =
      referenceUV_wrapImages L j X := by
  intro X
  have h : referenceUV_restoreSourceProduct j (x,y,d) = referenceUV_reanchor j X := rfl
  rw [h]
  have ha (i : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
      referenceUV_reanchor j X i - referenceUV_reanchor j X j = X i-X j := by
    simp [referenceUV_reanchor]
  have hw : referenceUV_wrapReanchor L j (referenceUV_reanchor j X) =
      referenceUV_wrapReanchor L j X := by
    funext i
    simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_relativeTorusPositions, ha]
  exact ⟨hw, by funext i; simp only [referenceUV_wrapImages, ha, hw]⟩

end TiltedIsing.Impl.RG
