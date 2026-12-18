-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Relabel the original occurrences of a native BBF deletion history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Relabel the ordered complement after deleting an original slot. -/
@[expose] def physicalT3DeleteSlotPerm {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    (i : Fin (q + 1)) : Equiv.Perm (Fin q) :=
  (finSuccAboveEquiv i).trans
    ((π.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ π i)
      (fun _ => π.injective.ne_iff.symm)).trans (finSuccAboveEquiv (π i)).symm)

/-- The complement enumeration commutes with the original permutation. -/
theorem physicalT3DeleteSlotPerm_apply {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    (i : Fin (q + 1)) (j : Fin q) :
    (π i).succAbove (physicalT3DeleteSlotPerm π i j) = π (i.succAbove j) := by
  exact congrArg Subtype.val ((finSuccAboveEquiv (π i)).apply_symm_apply _)

/-- Transport the deletion history along the two original permutations.
Each recursive step relabels only the complement of its deleted slots. -/
@[expose] def physicalT3DeletionRelabel : ∀ (r q : ℕ),
    Equiv.Perm (Fin q) → Equiv.Perm (Fin q) → Equiv.Perm (ContractionHistory q r)
  | 0, _, _, _ => Equiv.refl _
  | _ + 1, 0, _, _ => Equiv.refl _
  | r + 1, q + 1, b, w =>
    let S := (Equiv.prodAssoc (Fin (q+1)) (Fin (q+1)) (ContractionHistory q r)).symm.trans
      (Equiv.sigmaEquivProd (Fin (q+1) × Fin (q+1)) (ContractionHistory q r)).symm
    S.trans ((Equiv.sigmaCongr (Equiv.prodCongr b w) (fun i =>
      physicalT3DeletionRelabel r q (physicalT3DeleteSlotPerm b i.1)
        (physicalT3DeleteSlotPerm w i.2))).trans S.symm)

/-- Selected black and white slots keep their order and are sent to
exactly their original permuted labels. -/
theorem physicalT3DeletionRelabel_selected {r q : ℕ}
    (b w : Equiv.Perm (Fin q)) (h : ContractionHistory q r) :
    let h' := physicalT3DeletionRelabel r q b w h
    contractionHistoryBlack h' = (contractionHistoryBlack h).map b ∧
      contractionHistoryWhite h' = (contractionHistoryWhite h).map w := by
  induction r generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      let u := physicalT3DeleteSlotPerm b i
      let v := physicalT3DeleteSlotPerm w j
      have hh := ih u v h
      dsimp only at hh
      change contractionHistoryBlack (r := r + 1) (q := q + 1)
          (b i, w j, physicalT3DeletionRelabel r q u v h) = _ ∧
        contractionHistoryWhite (r := r + 1) (q := q + 1)
          (b i, w j, physicalT3DeletionRelabel r q u v h) = _
      simp only [contractionHistoryBlack, contractionHistoryWhite, hh.1, hh.2, List.map_cons,
        List.cons.injEq, true_and, List.map_map]
      exact ⟨congrArg (fun f => (contractionHistoryBlack h).map f)
          (funext (physicalT3DeleteSlotPerm_apply b i)),
        congrArg (fun f => (contractionHistoryWhite h).map f)
          (funext (physicalT3DeleteSlotPerm_apply w j))⟩

/-- The relabelled history remains on the same ordered BBF tree. Its
compatibility is read at the original black and white owners. -/
@[expose] noncomputable def physicalT3CompatibleDeletionRelabel
    {V : Type*} [Fintype V] [LinearOrder V]
    (S : List (ForestPair V)) {q : ℕ} (b w : Equiv.Perm (Fin q))
    (black white : Fin q → V) :
    ↥(compatibleContractionHistories S (black ∘ b) (white ∘ w)) ≃
      ↥(compatibleContractionHistories S black white) := by
  refine (physicalT3DeletionRelabel S.length q b w).subtypeEquiv ?_
  intro h
  simp only [compatibleContractionHistories, Finset.mem_filter, Finset.mem_univ, true_and,
    jetKernelOneStep_history_compatible_slots]
  obtain ⟨hb, hw⟩ := physicalT3DeletionRelabel_selected b w h
  rw [hb, hw, List.zipWith_map]
  rfl

end TiltedIsing.Impl.RG.Packet3

