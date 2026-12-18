-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletVacuumChoices
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # The canonical patch slots in the moving ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- A complete patch word contains one occurrence of each colour per
patch slot, over all inputs. This is the occurrence carrier before the
fully contracted choice in the zero-source BBF expansion. -/
private theorem patchWord_label_bijective {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ) :
    Function.Bijective (firstTreeInputSlotLabel (firstTreePatchWord n)) := by
  constructor
  · intro i j h
    apply firstTreeInputWordFamily_position_injective (firstTreePatchWord n)
      (firstTreePatchWord_nodup n)
    apply Prod.ext _ h
    exact (firstTreePatchSlotLabel_owner n i).symm.trans
      ((congrArg (fun x => x.1.1) h).trans (firstTreePatchSlotLabel_owner n j))
  · rintro ⟨⟨v, j⟩, c⟩
    have hm : (⟨v, j⟩, c) ∈ firstTreePatchWord n v := by
      cases c
      · exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    refine ⟨(firstTreeInputSlotEnum (firstTreePatchWord n)).symm ⟨v, i⟩, ?_⟩
    change (fun slot : FirstTreeInputSlot (firstTreePatchWord n) =>
      (firstTreePatchWord n slot.1).get slot.2)
        (firstTreeInputSlotEnum (firstTreePatchWord n)
          ((firstTreeInputSlotEnum (firstTreePatchWord n)).symm ⟨v, i⟩)) = _
    rw [Equiv.apply_symm_apply]
    exact hi

/-- The full fast choice has exactly one row and one column per
canonical dimer, and no external slots (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_fullChoice_roleCounts
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
    firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ∧
      firstTreeRoleCount role .external = 0 ∧
      firstTreeRoleCount role .fastBlack = ∑ v, n v := by
  intro label role
  let e := Equiv.ofBijective label (patchWord_label_bijective n)
  have he (j) : role j = if (e j).2 then .fastBlack else .fastWhite := by
    simp [role, e, firstTreeChoiceRole]
  have hinj : Function.Injective (fun b : Bool => if b then FirstTreeFieldRole.fastBlack
      else FirstTreeFieldRole.fastWhite) := by
    intro b b' h
    cases b <;> cases b' <;> simp_all
  have h (c : Bool) :
      firstTreeRoleCount role (if c then .fastBlack else .fastWhite) =
        Fintype.card (Σ v, Fin (n v)) := by
    apply Fintype.card_congr
    refine
      { toFun := fun j => (e j.val).1
        invFun := fun p => ⟨e.symm (p, c), by rw [he, Equiv.apply_symm_apply]⟩
        left_inv := ?_
        right_inv := fun p => congrArg Prod.fst (e.apply_symm_apply (p, c)) }
    intro j
    apply Subtype.ext
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    have hj := j.property
    rw [he] at hj
    exact (hinj hj).symm
  letI : IsEmpty {j // role j = .external} := by
    constructor
    intro j
    have hj := j.property
    rw [he] at hj
    split at hj <;> cases hj
  exact ⟨(h false).trans (h true).symm, Fintype.card_of_isEmpty, by
    simpa using h true⟩

/-- The row and column owners used by the rooted winding estimate
coincide with the owners of the corresponding relabelled BBF slots
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_fullChoice_slotOwners
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ) :
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role hbal)
    let idx := firstTreePatchEnum n ∘ firstTreePatchSlotIndex n
    (∀ i, (idx (firstTreeRoleBlackSlot role hbal i)).1 = a.blackVertex i) ∧
      (∀ j, (idx (firstTreeRoleWhiteSlot role hbal j)).1 = a.whiteVertex j) := by
  intro words role hbal a idx
  exact ⟨fun i => firstTreePatchEnum_slotIndex_fst n _, fun j => firstTreePatchEnum_slotIndex_fst n _⟩

private theorem vacuumBBF_emptyExternal_sum
    {V : Type*} [Fintype V] [LinearOrder V] {q t d : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin t → GeneratorSpace d) (ht : t = 0) :
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily V (q + q + t)) ht) a
    (∀ j, vacuum.blackVertex j = a.blackVertex j) ∧
    (∀ j, vacuum.whiteVertex j = a.whiteVertex j) ∧
    (∑ S ∈ wickSpanningTrees (V := V),
      ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ∑ label, torusFirstStepBBFCoordinateSummand a C e ∅ S h label) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex,
          torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0 := by
  subst t
  have he : e = Fin.elim0 := Subsingleton.elim _ _
  simp only [he]
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro h _
  exact Finset.sum_eq_single_of_mem Fin.elim0 (Finset.mem_univ _) fun label _ hlabel =>
    (hlabel (Subsingleton.elim _ _)).elim

/-- The full canonical BBF coordinate at zero exterior degree is a
sum over only trees and compatible histories. Each summand has the
zero-external occurrence family required by the signed forest and
principal-image estimates (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_canonicalBBF_eq_fullHistories
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ) {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))) → Fin m)
    (e : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))) → GeneratorSpace d) :
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily V (q + q + t)) counts.2.1) f
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role hbal)
      (w ∘ firstTreeRoleWhiteSlot role hbal)
    let idx := firstTreePatchEnum n ∘ firstTreePatchSlotIndex n
    (∀ i, (idx (firstTreeRoleBlackSlot role hbal i)).1 = vacuum.blackVertex i) ∧
    (∀ j, (idx (firstTreeRoleWhiteSlot role hbal j)).1 = vacuum.whiteVertex j) ∧
    torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words) (fun j => (label j).2) b w e ∅ =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex,
          torusFirstStepBBFCoordinateSummand (d := d) vacuum C' Fin.elim0 ∅ S h Fin.elim0 := by
  intro words label role q counts hbal f vacuum C' idx
  have hm := vacuumBBF_emptyExternal_sum f C' (e ∘ firstTreeRoleExternalSlot role hbal) counts.2.1
  have howner := lastMode_movingVacuum_fullChoice_slotOwners n hbal
  refine ⟨fun i => (howner.1 i).trans (hm.1 i).symm,
    fun j => (howner.2 j).trans (hm.2.1 j).symm, ?_⟩
  exact (lastMode_movingVacuum_bbfCoordinateSum_eq_fullChoice C (firstTreeInputWordFamily words)
    (fun j => (label j).2) b w e hbal).trans hm.2.2

end TiltedIsing.Impl.Transfer
