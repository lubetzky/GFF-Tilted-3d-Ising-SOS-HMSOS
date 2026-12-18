-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedNativeLayout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedNativeLayout

/-! # Swapping the two original native primitive owners -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Equiv

/-- Transport original owner-position occurrences across the swap of
the two input words. The entry at each finite position remains the same
even when the two inputs have identical physical labels. -/
@[expose] noncomputable def uvBinaryOwnerSwapSlots {X : Type*} (W : Fin 2 → List X) :
    Fin (Fintype.card (FirstTreeInputSlot (W ∘ swap 0 1))) ≃
      Fin (Fintype.card (FirstTreeInputSlot W)) :=
  (firstTreeInputSlotEnum _).trans
    ((Equiv.sigmaCongrLeft (β := fun o => Fin (W o).length) (swap 0 1)).trans
      (firstTreeInputSlotEnum W).symm)

/-- On the actual labelled occurrence families the swap preserves the
physical label and the within-owner order. The owner changes by the
same transposition as the input tuple. -/
theorem uvBinaryOwnerSwapSlots_readout {X : Type*} (W : Fin 2 → List X)
    {n : ℕ} (r : Fin n ≃ Fin (Fintype.card (FirstTreeInputSlot W))) :
    let U := W ∘ swap 0 1
    let s := uvBinaryOwnerSwapSlots W
    let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily W) r
    let b := firstTreeOccurrenceRelabel (firstTreeInputWordFamily U) (r.trans s.symm)
    (∀ j, firstTreeInputSlotLabel U (s.symm (r j)) = firstTreeInputSlotLabel W (r j)) ∧
    (∀ j, swap 0 1 (b.owner j) = a.owner j) ∧
    ∀ i, b.words i = a.words (swap 0 1 i) := by
  intro U s a b
  have hslot (j : Fin (Fintype.card (FirstTreeInputSlot U))) :
      firstTreeInputSlotEnum W (s j) =
        Equiv.sigmaCongrLeft (β := fun o => Fin (W o).length) (swap 0 1)
          (firstTreeInputSlotEnum U j) := by
    simp only [s, uvBinaryOwnerSwapSlots, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hlabel (j : Fin (Fintype.card (FirstTreeInputSlot U))) :
      firstTreeInputSlotLabel U j = firstTreeInputSlotLabel W (s j) := by
    unfold firstTreeInputSlotLabel
    rw [hslot]
    rfl
  refine ⟨fun j => (hlabel (s.symm (r j))).trans
    (congrArg (firstTreeInputSlotLabel W) (s.apply_symm_apply (r j))), ?_, ?_⟩
  · intro j
    have h := congrArg Sigma.fst (hslot (s.symm (r j)))
    rw [s.apply_symm_apply] at h
    exact h.symm
  · intro i
    simp only [b, a, firstTreeOccurrenceRelabel, firstTreeInputWordFamily, firstTreeInputSlotWord,
      List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change r.symm (s ((firstTreeInputSlotEnum U).symm ⟨i, j⟩)) =
      r.symm ((firstTreeInputSlotEnum W).symm ⟨swap 0 1 i, j⟩)
    rw [show s ((firstTreeInputSlotEnum U).symm ⟨i, j⟩) =
        (firstTreeInputSlotEnum W).symm ⟨swap 0 1 i, j⟩ by
      apply (firstTreeInputSlotEnum W).injective
      rw [hslot, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl]

/-- Swapping the original ordered input words turns either reference
layout of the released bridge into the other. The attached occurrence
labels are identified by `uvBinaryOwnerSwapSlots_readout`. -/
theorem uvReleasedBridge_swappedOwnerWords {X : Type*} (W : Fin 2 → List X)
    (r : Fin 8 ≃ Fin (Fintype.card (FirstTreeInputSlot W)))
    (wordLength : ∀ i, (W i).length = 4) (σ τ : Perm (Fin 4)) (flip : Bool) :
    let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily W) r
    let b := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (W ∘ swap 0 1))
      (r.trans (uvBinaryOwnerSwapSlots W).symm)
    a.words 0 ++ a.words 1 = List.ofFn (uvReleasedBridgeFastOrder σ τ flip) →
    b.words 0 ++ b.words 1 = List.ofFn (uvReleasedBridgeFastOrder σ τ (!flip)) := by
  intro a b ha
  have hb := (uvBinaryOwnerSwapSlots_readout W r).2.2
  have h₀ : b.words 0 = a.words 1 := hb 0
  have h₁ : b.words 1 = a.words 0 := hb 1
  rw [h₀, h₁]
  let q := List.ofFn (uvReleasedBridgeFastOrder 1 1 false ∘ Fin.castAdd 4 ∘ σ)
  let s := List.ofFn (uvReleasedBridgeFastOrder 1 1 false ∘ Fin.natAdd 4 ∘ τ)
  have hq : q.length = 4 := List.length_ofFn
  have hs : s.length = 4 := List.length_ofFn
  have hl (i : Fin 2) : (a.words i).length = 4 := by
    change ((firstTreeInputSlotWord W i).map r.symm).length = 4
    simp only [firstTreeInputSlotWord, List.length_map, List.length_ofFn]
    exact wordLength i
  cases flip
  · rw [nativeBridgeOrder_as_append σ τ false] at ha
    have hab : a.words 0 ++ a.words 1 = q ++ s := by
      simpa only [Bool.false_eq_true, ite_false, List.ofFn_fin_append] using ha
    have hq' : a.words 0 = q := by
      simpa [List.take_append, hl 0, hq] using congrArg (List.take 4) hab
    have hs' : a.words 1 = s := by
      simpa [List.drop_append, hl 0, hq] using congrArg (List.drop 4) hab
    change _ = List.ofFn (uvReleasedBridgeFastOrder σ τ true)
    rw [nativeBridgeOrder_as_append σ τ true]
    simp only [ite_true, List.ofFn_fin_append]
    change a.words 1 ++ a.words 0 = s ++ q
    rw [hs', hq']
  · rw [nativeBridgeOrder_as_append σ τ true] at ha
    have hab : a.words 0 ++ a.words 1 = s ++ q := by
      simpa only [ite_true, List.ofFn_fin_append] using ha
    have hs' : a.words 0 = s := by
      simpa [List.take_append, hl 0, hs] using congrArg (List.take 4) hab
    have hq' : a.words 1 = q := by
      simpa [List.drop_append, hl 0, hs] using congrArg (List.drop 4) hab
    change _ = List.ofFn (uvReleasedBridgeFastOrder σ τ false)
    rw [nativeBridgeOrder_as_append σ τ false]
    simp only [Bool.false_eq_true, ite_false, List.ofFn_fin_append]
    change a.words 1 ++ a.words 0 = q ++ s
    rw [hq', hs']

end TiltedIsing.Impl.RG.Packet3
