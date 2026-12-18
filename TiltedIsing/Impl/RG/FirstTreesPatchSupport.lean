-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatchEndpoints
public import TiltedIsing.Impl.RG.FirstTreesPlanarWords
import Mathlib.Tactic

/-! # The transformed anchors use exactly the original pattern support

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The Fourier-coordinate reflection is a bijection of
vertices. Canonical selected-patch enumerations preserve the original
support, its size and its rooted membership, rather than replacing it
by an independently chosen support for the tree sum.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Reflection used by the source Fourier coordinates, retaining colour. -/
def firstTreePatchVertexEquiv : HexVertex ≃ HexVertex where
  toFun x := (selectedPatchFourierCoord (-x.1),x.2)
  invFun x := (selectedPatchFourierCoord (-x.1),x.2)
  left_inv x := by ext <;> simp [selectedPatchFourierCoord]
  right_inv x := by ext <;> simp [selectedPatchFourierCoord]

/-- Reorienting a dimer preserves its two original vertices. -/
theorem firstTreePlanarWord_support (P : RGPlanarPattern) :
    (firstTreePlanarWord P).toFinset = rgPlanarPatternSupportFinset P := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact firstTreePlanarWord_mem_support P x (List.mem_toFinset.mp hx)
  · rw [List.toFinset_card_of_nodup (firstTreePlanarWord_nodup P),
      firstTreePlanarWord_length,rgPlanarPatternSupportFinset_card]

/-- The two original colour classes of an RG pattern are its actual
physical support. No covering assumption enters this equality. -/
theorem firstTreePlanarPattern_colour_support (P : RGPlanarPattern) :
    selectedPatchAmbientVertices (firstNodePattern P).black (firstNodePattern P).white =
      rgPlanarPatternSupportFinset P := by
  rw [← firstTreePlanarWord_support]
  ext x
  rcases x with ⟨z,c⟩
  rw [selectedPatchAmbientVertices,Finset.mem_union]
  simp only [Finset.product_eq_sprod,Finset.mem_product]
  simp only [Finset.mem_singleton,SelectedPatchPattern.black,SelectedPatchPattern.white,
    Finset.mem_image,List.mem_toFinset,firstTreePlanarWord,List.mem_flatMap,
    Finset.mem_toList,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨⟨e,he,heq⟩,hc⟩ | ⟨⟨e,he,heq⟩,hc⟩)
    · exact ⟨e,he,Or.inl (Prod.ext heq.symm hc)⟩
    · exact ⟨e,he,Or.inr (Prod.ext heq.symm hc)⟩
  · rintro ⟨e,he,hx | hx⟩
    · exact Or.inl ⟨⟨e,he,congrArg Prod.fst hx.symm⟩,congrArg Prod.snd hx⟩
    · exact Or.inr ⟨⟨e,he,congrArg Prod.fst hx.symm⟩,congrArg Prod.snd hx⟩

/-- Every selected-patch enumeration of the two actual input colour
classes has precisely the reflected original support used by the
physical contraction anchors. -/
theorem firstTreePatchSupport_eq_pattern {n t : ℕ}
    (S : SelectedPatchSupport n t) (P : RGPlanarPattern)
    (hB : Set.range S.black = ((firstNodePattern P).black : Set HexCoord))
    (hW : Set.range S.white = ((firstNodePattern P).white : Set HexCoord)) :
    firstTreePatchSupport S = (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv := by
  rw [← firstTreePlanarPattern_colour_support P]
  ext x
  simp only [firstTreePatchSupport,Finset.mem_union,Finset.mem_image,Finset.mem_univ,
    true_and,firstTreePatchWhitePosition]
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · refine ⟨blackVertex (S.black i),?_,rfl⟩
      apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨Set.ext_iff.mp hB _ |>.mp ⟨i,rfl⟩,by simp [blackVertex]⟩
    · refine ⟨whiteVertex (S.white i),?_,rfl⟩
      apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Set.ext_iff.mp hW _ |>.mp ⟨i,rfl⟩,by simp [whiteVertex]⟩
  · rintro ⟨y,hy,rfl⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hy,hc⟩ := Finset.mem_product.mp hy
      obtain ⟨i,hi⟩ := Set.ext_iff.mp hB y.1 |>.mpr hy
      left
      refine ⟨i,?_⟩
      have he : y = blackVertex (S.black i) := Prod.ext hi.symm (Finset.mem_singleton.mp hc)
      rw [he]
      rfl
    · obtain ⟨hy,hc⟩ := Finset.mem_product.mp hy
      obtain ⟨i,hi⟩ := Set.ext_iff.mp hW y.1 |>.mpr hy
      right
      refine ⟨i,?_⟩
      have he : y = whiteVertex (S.white i) := Prod.ext hi.symm (Finset.mem_singleton.mp hc)
      rw [he]
      rfl

end TiltedIsing.Impl.RG
