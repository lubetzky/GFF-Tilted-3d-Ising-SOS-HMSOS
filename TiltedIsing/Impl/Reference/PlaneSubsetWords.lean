-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrientation
public import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
import Mathlib.Tactic

/-! # The words of the occurrence family of a retained subset

Step (b4-leaf). The word of every vertex of `NativePositionRetainedSubset.occurrences`
lists the three-block indices of the occurrences of the incoming block, in the order of the
incoming block; this is the form of the slot compatibility needed to compare the plane readout
with the lattice routed integral. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section

variable {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}

theorem centeredProjectedWickSlot_eq {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    centeredProjectedWickSlot β k hb =
      (slotEnum (firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
        (firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external)).trans
        ((firstTreeBalancedRoleEnum (referenceUV_torusPlacedRole β k) hb).trans
          (jetKernelOneStepInputEnum f).symm) := by
  unfold centeredProjectedWickSlot slotEnum
  rfl

theorem slotEnum_symm_trans {q t N : ℕ} {X : Type*} (e : Fin (q + q + t) ≃ Fin N) (E : X ≃ Fin N)
    (y : X) :
    slotEnum q t (((slotEnum q t).trans (e.trans E.symm)).symm y) = e.symm (E y) := by
  simp

/-- The word of a vertex of the occurrence family of a retained subset lists the three-block
indices of the occurrences of the incoming block, in the order of the block. -/
theorem NativePositionRetainedSubset.occurrences_words (K : NativePositionRetainedSubset f β)
    (v : Fin (r + 1)) :
    K.occurrences.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum K.pairs K.degree (K.pick.symm ⟨v, x⟩)) := by
  unfold NativePositionRetainedSubset.occurrences firstTreeOccurrenceRelabel
  change (jetKernelOneStepInputWords f v).map _ = _
  unfold jetKernelOneStepInputWords
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun x => ?_)
  have hpick : K.pick = (slotEnum K.pairs K.degree).trans
      ((firstTreeBalancedRoleEnum K.role K.balanced).trans (jetKernelOneStepInputEnum f).symm) :=
    centeredProjectedWickSlot_eq β K.placement K.balanced
  have h1 : slotEnum K.pairs K.degree (K.pick.symm ⟨v, x⟩) =
      (firstTreeBalancedRoleEnum K.role K.balanced).symm (jetKernelOneStepInputEnum f ⟨v, x⟩) := by
    rw [hpick]
    exact slotEnum_symm_trans _ _ _
  exact h1.symm

theorem role_eq_black {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (j : Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (h : referenceUV_torusPlacedRole β k j = .fastBlack) :
    (β ((jetKernelOneStepInputEnum f).symm j).1 ((jetKernelOneStepInputEnum f).symm j).2).2 =
      true := by
  unfold referenceUV_torusPlacedRole at h
  dsimp only at h
  generalize k ((jetKernelOneStepInputEnum f).symm j).1 ((jetKernelOneStepInputEnum f).symm j).2 = o
    at h
  rcases o with _ | a
  · cases hc : (β ((jetKernelOneStepInputEnum f).symm j).1
        ((jetKernelOneStepInputEnum f).symm j).2).2 <;> simp_all
  · simp at h

theorem role_eq_white {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (j : Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (h : referenceUV_torusPlacedRole β k j = .fastWhite) :
    (β ((jetKernelOneStepInputEnum f).symm j).1 ((jetKernelOneStepInputEnum f).symm j).2).2 =
      false := by
  unfold referenceUV_torusPlacedRole at h
  dsimp only at h
  generalize k ((jetKernelOneStepInputEnum f).symm j).1 ((jetKernelOneStepInputEnum f).symm j).2 = o
    at h
  rcases o with _ | a
  · cases hc : (β ((jetKernelOneStepInputEnum f).symm j).1
        ((jetKernelOneStepInputEnum f).symm j).2).2 <;> simp_all
  · simp at h

theorem centeredProjectedWickSlot_colour_black {b t : ℕ} {f : Fin b → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (i : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)) :
    (β (centeredProjectedWickSlot β k hb (.inl i)).1 (centeredProjectedWickSlot β k hb (.inl i)).2).2 =
      true := by
  have hpick := centeredProjectedWickSlot_eq β k hb
  have h := firstTreeBalancedRoleEnum_black (referenceUV_torusPlacedRole β k) hb i
  have hj : (jetKernelOneStepInputEnum f).symm
      (firstTreeBalancedRoleEnum (referenceUV_torusPlacedRole β k) hb
        (Fin.castAdd _ (Fin.castAdd _ i))) = centeredProjectedWickSlot β k hb (.inl i) := by
    rw [hpick]
    simp
  have := role_eq_black β k _ h
  rwa [hj] at this

theorem centeredProjectedWickSlot_colour_white {b t : ℕ} {f : Fin b → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (i : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)) :
    (β (centeredProjectedWickSlot β k hb (.inr (.inl i))).1
      (centeredProjectedWickSlot β k hb (.inr (.inl i))).2).2 = false := by
  have hpick := centeredProjectedWickSlot_eq β k hb
  have h := firstTreeBalancedRoleEnum_white (referenceUV_torusPlacedRole β k) hb i
  have hj : (jetKernelOneStepInputEnum f).symm
      (firstTreeBalancedRoleEnum (referenceUV_torusPlacedRole β k) hb
        (Fin.castAdd _ (Fin.natAdd _ i))) = centeredProjectedWickSlot β k hb (.inr (.inl i)) := by
    rw [hpick]
    simp
  have := role_eq_white β k _ h
  rwa [hj] at this

/-- The occurrence of a black slot of the datum has the colour `true`. -/
theorem NativePositionRetainedSubset.colour_black (K : NativePositionRetainedSubset f β)
    (i : Fin K.pairs) :
    (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).2 = true :=
  centeredProjectedWickSlot_colour_black β K.placement K.balanced i

/-- The occurrence of a white slot of the datum has the colour `false`. -/
theorem NativePositionRetainedSubset.colour_white (K : NativePositionRetainedSubset f β)
    (i : Fin K.pairs) :
    (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).2 = false :=
  centeredProjectedWickSlot_colour_white β K.placement K.balanced i

theorem slotExchange_symm_slotEnum (q t : ℕ) (y : Fin q ⊕ (Fin q ⊕ Fin t)) :
    (slotExchange q t).symm (slotEnum q t y) = slotEnum q t ((blockExchange q t).symm y) := by
  rw [Equiv.symm_apply_eq, slotExchange_slotEnum, Equiv.apply_symm_apply]

/-- The words of the exchanged family list the three-block indices of the exchanged slot
enumeration. -/
theorem exchanged_words {q t : ℕ} (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q t (pick.symm ⟨v, x⟩))) (v : Fin (r + 1)) :
    (exchangedFamily A).words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q t ((exchangedPick pick).symm ⟨v, x⟩)) := by
  change (A.words v).map (slotExchange q t).symm = _
  rw [hwords v, List.map_ofFn]
  refine congrArg List.ofFn (funext fun x => ?_)
  change (slotExchange q t).symm (slotEnum q t (pick.symm ⟨v, x⟩)) =
    slotEnum q t ((pick.symm.trans (blockExchange q t).symm) ⟨v, x⟩)
  rw [slotExchange_symm_slotEnum]
  rfl

/-- The retained compatibility of the exchanged slot enumeration of a retained subset. -/
theorem NativePositionRetainedSubset.exchanged_retained (K : NativePositionRetainedSubset f β)
    (a : Fin K.degree) :
    (exchangedPick K.pick (.inr (.inr a))).1 =
      (exchangedFamily K.occurrences).owner (Fin.natAdd (K.pairs + K.pairs) a) := by
  rw [exchangedPick_inr_inr, exchangedFamily_owner_retained]
  exact K.pick_retained_vertex a

end

end TiltedIsing.Impl.Reference.Packet7R1
