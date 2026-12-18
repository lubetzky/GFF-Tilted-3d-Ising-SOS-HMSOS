-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchSum
import Mathlib.Tactic

/-! # Fill the balanced complement of an actual patch family

The proof of Proposition 5.5 [`prop:fat_pattern`] pairs the remaining black and white vertices arbitrarily
in an identity block. The construction below derives the required
balance from equal ambient cardinalities and the coordinate injections
of the selected patches. It does not assume a determinant gain.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Enumerate a finite coordinate set, without changing its physical
vertices. Used only for the arbitrary identity-complement pairing. -/
@[expose] noncomputable def selectedPatchCoordinateEnumeration (B : Finset HexCoord) :
    Fin B.card ≃ B := Fintype.equivOfCardEq (by simp)

/-- Identity block on any balanced pair of finite coordinate sets. -/
@[expose] noncomputable def selectedPatchIdentitySupport (B W : Finset HexCoord)
    (hBW : B.card = W.card) : SelectedPatchSupport B.card 0 where
  black i := (selectedPatchCoordinateEnumeration B i).val
  white i := ((selectedPatchCoordinateEnumeration W) (Fin.cast hBW i)).val
  black_injective := Subtype.val_injective.comp (selectedPatchCoordinateEnumeration B).injective
  white_injective := Subtype.val_injective.comp
    ((selectedPatchCoordinateEnumeration W).injective.comp (Fin.cast_injective hBW))
  patch := fun _ => none

theorem selectedPatchIdentitySupport_matrix (B W : Finset HexCoord)
    (hBW : B.card = W.card) (w : LiquidHoneycombWeights) :
    selectedPatchMatrix (selectedPatchIdentitySupport B W hBW) w = 1 := by
  ext i j
  simp [selectedPatchMatrix,selectedPatchIdentitySupport,Matrix.one_apply]

theorem selectedPatchIdentitySupport_residual_card (B W : Finset HexCoord)
    (hBW : B.card = W.card) :
    Fintype.card (selectedPatchIdentitySupport B W hBW).Residual = B.card := by
  have he : ∀ i, ¬(selectedPatchIdentitySupport B W hBW).IsInterior i := by
    intro i hi
    exact hi.1 rfl
  simp only [SelectedPatchSupport.Residual,he,not_false_eq_true,Fintype.card_subtype_true,
    Fintype.card_fin]

/-- Removing the selected black or white coordinates leaves equal
numbers of vertices. This is the complement balance in the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
theorem selectedPatch_complement_balance {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    (B \ Finset.univ.image S.black).card = (W \ Finset.univ.image S.white).card := by
  have hb : Finset.univ.image S.black ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB i
  have hw : Finset.univ.image S.white ⊆ W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hW i
  rw [Finset.card_sdiff_of_subset hb,Finset.card_sdiff_of_subset hw,
    Finset.card_image_of_injective _ S.black_injective,
    Finset.card_image_of_injective _ S.white_injective,hBW]

/-- Fill all unused ambient vertices by their actual identity block.
The resulting coordinate ranges are proved to be the ambient sets. -/
@[expose] noncomputable def SelectedPatchSupport.fill {n t : ℕ}
    (S : SelectedPatchSupport n t) (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    SelectedPatchSupport (n+(B \ Finset.univ.image S.black).card) (t+0) :=
  let C := selectedPatchIdentitySupport (B \ Finset.univ.image S.black)
    (W \ Finset.univ.image S.white) (selectedPatch_complement_balance S B W hBW hB hW)
  S.join C
    (fun i j h => (Finset.mem_sdiff.mp
      (selectedPatchCoordinateEnumeration (B \ Finset.univ.image S.black) j).property).2
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))
    (fun i j h => (Finset.mem_sdiff.mp
      ((selectedPatchCoordinateEnumeration (W \ Finset.univ.image S.white))
        (Fin.cast (selectedPatch_complement_balance S B W hBW hB hW) j)).property).2
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))

/-- Filling does not change the selected-patch determinant. -/
theorem selectedPatch_fill_det {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W)
    (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix (S.fill B W hBW hB hW) w).det = (selectedPatchMatrix S w).det := by
  unfold SelectedPatchSupport.fill
  rw [selectedPatchMatrix_join_det,selectedPatchIdentitySupport_matrix,Matrix.det_one,mul_one]

/-- The precise global row budget: selected-patch losses plus the
number of uncovered black vertices, with no assumed smallness. -/
theorem selectedPatch_fill_residual_card_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    Fintype.card (S.fill B W hBW hB hW).Residual ≤
      Fintype.card S.Residual + (B \ Finset.univ.image S.black).card := by
  unfold SelectedPatchSupport.fill
  exact (selectedPatch_join_residual_card_le _ _ _ _).trans_eq
    (congrArg (fun c => Fintype.card S.Residual+c)
      (selectedPatchIdentitySupport_residual_card _ _ _))

/-- The assembled support has exactly the ambient size, not the size
of an enlarged or repeated vertex family. -/
theorem selectedPatch_fill_size {n t : ℕ} (S : SelectedPatchSupport n t)
    (B : Finset HexCoord) (hB : ∀ i, S.black i ∈ B) :
    n+(B \ Finset.univ.image S.black).card = B.card := by
  have hb : Finset.univ.image S.black ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB i
  have hc := Finset.card_sdiff_add_card_eq_card hb
  rw [Finset.card_image_of_injective _ S.black_injective] at hc
  simpa [Nat.add_comm] using hc

theorem selectedPatch_join_black_range {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j) :
    Set.range (S.join T hb hw).black = Set.range S.black ∪ Set.range T.black := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simp [SelectedPatchSupport.join]⟩
    | right i => exact Or.inr ⟨i,by simp [SelectedPatchSupport.join]⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Fin.castAdd m i,by simp [SelectedPatchSupport.join]⟩
    · exact ⟨Fin.natAdd n i,by simp [SelectedPatchSupport.join]⟩

theorem selectedPatch_join_white_range {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j) :
    Set.range (S.join T hb hw).white = Set.range S.white ∪ Set.range T.white := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simp [SelectedPatchSupport.join]⟩
    | right i => exact Or.inr ⟨i,by simp [SelectedPatchSupport.join]⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Fin.castAdd m i,by simp [SelectedPatchSupport.join]⟩
    · exact ⟨Fin.natAdd n i,by simp [SelectedPatchSupport.join]⟩

theorem selectedPatchIdentitySupport_black_range (B W : Finset HexCoord)
    (hBW : B.card = W.card) :
    Set.range (selectedPatchIdentitySupport B W hBW).black = (B : Set HexCoord) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (selectedPatchCoordinateEnumeration B i).property
  · intro hx
    refine ⟨(selectedPatchCoordinateEnumeration B).symm ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val ((selectedPatchCoordinateEnumeration B).apply_symm_apply _)

theorem selectedPatchIdentitySupport_white_range (B W : Finset HexCoord)
    (hBW : B.card = W.card) :
    Set.range (selectedPatchIdentitySupport B W hBW).white = (W : Set HexCoord) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (selectedPatchCoordinateEnumeration W (Fin.cast hBW i)).property
  · intro hx
    refine ⟨Fin.cast hBW.symm ((selectedPatchCoordinateEnumeration W).symm ⟨x,hx⟩),?_⟩
    have he (j : Fin W.card) : Fin.cast hBW (Fin.cast hBW.symm j) = j := by
      apply Fin.ext
      rfl
    change ((selectedPatchCoordinateEnumeration W)
      (Fin.cast hBW (Fin.cast hBW.symm ((selectedPatchCoordinateEnumeration W).symm ⟨x,hx⟩)))).val = x
    rw [he]
    exact congrArg Subtype.val ((selectedPatchCoordinateEnumeration W).apply_symm_apply _)

private theorem selectedPatch_range_union_complement {n : ℕ}
    (b : Fin n → HexCoord) (B : Finset HexCoord) (hB : ∀ i, b i ∈ B) :
    Set.range b ∪ ((B \ Finset.univ.image b : Finset HexCoord) : Set HexCoord) = B := by
  ext x
  simp only [Set.mem_union,Set.mem_range,Finset.mem_coe,Finset.mem_sdiff,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,rfl⟩ | ⟨hx,_⟩)
    · exact hB i
    · exact hx
  · intro hx
    by_cases hi : ∃ i, b i = x
    · exact Or.inl hi
    · exact Or.inr ⟨hx,hi⟩

/-- The filled black support is EXACTLY the original physical support. -/
theorem selectedPatch_fill_black_range {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    Set.range (S.fill B W hBW hB hW).black = (B : Set HexCoord) := by
  unfold SelectedPatchSupport.fill
  rw [selectedPatch_join_black_range,selectedPatchIdentitySupport_black_range]
  exact selectedPatch_range_union_complement S.black B hB

/-- The filled white support is EXACTLY the original physical support. -/
theorem selectedPatch_fill_white_range {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    Set.range (S.fill B W hBW hB hW).white = (W : Set HexCoord) := by
  unfold SelectedPatchSupport.fill
  rw [selectedPatch_join_white_range,selectedPatchIdentitySupport_white_range]
  exact selectedPatch_range_union_complement S.white W hW

end TiltedIsing.Impl.RG
