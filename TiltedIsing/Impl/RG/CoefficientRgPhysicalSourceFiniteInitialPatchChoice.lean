-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation

/-! # Independence of the moving ultraviolet cumulant from its auxiliary patches -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- Attach a thin or fat label to an interaction vertex. A bare vertex
keeps its physical edge as its only label. -/
@[expose] def movingSourceLabelInput (p : RGPlanarPattern ⊕ FirstSourceEdge)
    (fat : Bool) : FirstSourceCombinedInput :=
  p.map (fun P => (P, fat)) id

private theorem movingSourceLabel_zeroShift : firstBulkFourierShift 0 = 0 := rfl

private theorem movingSourceLabel_zeroTranslate (P : RGPlanarPattern) :
    P.1.1 = rgTranslatePlanarEdge 0 '' P.1.1 := by
  rw [show rgTranslatePlanarEdge 0 = id from by
    funext x
    rcases x with ⟨⟨x, a⟩, ⟨z, b⟩⟩
    simp [rgTranslatePlanarEdge, translateHex]]
  exact (Set.image_id _).symm

private theorem movingSourceLabel_support
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : RGPlanarPattern ⊕ FirstSourceEdge)
    (b b' : Bool) :
    firstTreePatchSupport (firstSourceCombinedData L M (movingSourceLabelInput p b')).2.2 =
      (firstTreePatchSupport (firstSourceCombinedData L M (movingSourceLabelInput p b)).2.2).image
        (translateHex (firstBulkFourierShift 0)) := by
  cases p with
  | inl P =>
    exact firstBulkCanonicalSupport_translate L L M M P P b b' 0
      (movingSourceLabel_zeroTranslate P)
  | inr a =>
    rw [movingSourceLabel_zeroShift, show translateHex 0 = id from by
      funext x
      rcases x with ⟨x, a⟩
      simp [translateHex], Finset.image_id]
    rfl

private theorem movingSourceLabel_word
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : RGPlanarPattern ⊕ FirstSourceEdge)
    (b b' : Bool) {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (f : Fin (firstSourceCombinedData L M (movingSourceLabelInput p b')).1 × Bool → Y) :
    let q := movingSourceLabelInput p b
    let q' := movingSourceLabelInput p b'
    let S := (firstSourceCombinedData L M q).2.2
    let S' := (firstSourceCombinedData L M q').2.2
    let e := firstBulkTranslatedSlotMap S S' (firstBulkFourierShift 0)
      (movingSourceLabel_support L M p b b')
    ((firstSourceCombinedWord L M q').map (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
      ((firstSourceCombinedWord L M q).map (fun x => ExteriorAlgebra.ι ℂ (f (e x)))).prod := by
  cases p with
  | inl P =>
    exact firstBulkCanonicalWord_prod_translate L L M M P P b b' 0
      (movingSourceLabel_zeroTranslate P) f
  | inr a =>
    exact firstBulkTranslatedSlotMap_one_word _ _ _ _ f

/-- Reordering the slots by their physical endpoints identifies the moving
cumulants at every choice of thin and fat labels. Both the moving fast
covariance and the moving slow external kernel enter the same reindexing,
with the signed paired words on both sides (the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstSourceCombinedCumulant_label_independent
    {ι : Type*} {C : FirstStepFamilyConstants}
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → RGPlanarPattern ⊕ FirstSourceEdge)
    (b b' : Fin (r + 1) → Bool) (coef : Fin (r + 1) → ℂ) :
    movingFirstSourceCombinedCumulant L M K y c site
        (fun v => movingSourceLabelInput (p v) (b' v)) coef =
      movingFirstSourceCombinedCumulant L M K y c site
        (fun v => movingSourceLabelInput (p v) (b v)) coef := by
  let q v := movingSourceLabelInput (p v) (b v)
  let q' v := movingSourceLabelInput (p v) (b' v)
  let S v := (firstSourceCombinedData L M (q v)).2.2
  let S' v := (firstSourceCombinedData L M (q' v)).2.2
  let hs v := movingSourceLabel_support L M (p v) (b v) (b' v)
  let e v := firstBulkTranslatedSlotMap (S v) (S' v) (firstBulkFourierShift 0) (hs v)
  let ew v i := (e v (i, true)).1
  let eb v i := (e v (i, false)).1
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb K y c site
    (firstBulkFourierShift 0)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).1)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).2)
    (fun v => firstSourceCombinedWord L M (q v)) coef
  have hmap (v x) : firstBulkPatchWordMap ew eb v x = e v x := by
    apply Prod.ext
    · rcases x with ⟨j, a⟩
      cases a <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S v) (S' v) _ (hs v) x).symm
  simp only [hmap] at he
  have hsite : (fun j => site j + firstBulkFourierShift 0) = site := by
    simp [movingSourceLabel_zeroShift]
  rw [hsite] at he
  unfold movingFirstSourceCombinedCumulant
  dsimp only
  convert he using 1
  congr 1
  funext v
  congr 1
  let g (x : Fin (firstSourceCombinedData L M (q' v)).1 × Bool) :=
    firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S' K y c site) (⟨v,x.1⟩,x.2)
  have hword := movingSourceLabel_word L M (p v) (b v) (b' v) g
  simpa only [g, firstBulkTranslatedSlotMap_color] using hword

end TiltedIsing.Impl.RG
