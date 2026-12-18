-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySlotReadout
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowWindows

/-! # Long-slot transport in the revised auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s s' : U.family.Sector)
local notation "S" => U.sectorEquiv s
local notation "S'" => U.sectorEquiv s'
local notation "TilesM" => PeriodicTile (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S) (InterfaceMatchingSector.Θ₂ S)
local notation "TilesN" => PeriodicTile (InterfaceMatchingSector.n S') (InterfaceMatchingSector.Θ₁ S') (InterfaceMatchingSector.Θ₂ S')
local notation "RefM" => interfacePerturbedContactFaces U s (auxiliaryReference S)
local notation "RefN" => interfacePerturbedContactFaces U s' (auxiliaryReference S')

private theorem occupied_of_long {M : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory M)
    (d : AuxiliaryLiftFirstRawOwner X) (L : ℕ) (hL : 0 < L)
    (j : AuxiliaryOldOwnerSlot X d) (hj : L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard) :
    j ∈ Set.range (fun q : ↥(auxiliaryLiftFirstRetainedOwnerFaces X d) =>
      auxiliaryOldOwnerSlot X d q.val) := by
  obtain ⟨q, hq, h⟩ := Set.nonempty_of_ncard_ne_zero
    (show (auxiliaryLiftFirstRetainedSlot X d j).ncard ≠ 0 from by omega)
  exact ⟨⟨q, hq⟩, h⟩

/-- A copied owner reindexes its complete long sorting slots, preserving
their lengths and the tile code of every retained face. -/
theorem auxiliaryLiftFirst_ownerLongSlots_copy
    (X : AuxiliaryInterfaceHistory S) (Y : AuxiliaryInterfaceHistory S')
    (d : AuxiliaryLiftFirstRawOwner X) (d' : AuxiliaryLiftFirstRawOwner Y)
    (p : TilesM ↪ TilesN)
    (L : ℕ) (hL : 0 < L)
    (i : Fin 3)
    (hi : d.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2) = i)
    (hi' : d'.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2) = i)
    (e : AuxiliaryLiftFirstOccupiedSlots (auxiliaryPeriodMap S) i (auxiliaryLiftFirstRetainedOwnerFaces X d) ≃
      AuxiliaryLiftFirstOccupiedSlots (auxiliaryPeriodMap S') i (auxiliaryLiftFirstRetainedOwnerFaces Y d'))
    (ht : ∀ k, p '' auxiliaryLiftFirstSlotTiles S i (auxiliaryLiftFirstRetainedOwnerFaces X d) k.val =
      auxiliaryLiftFirstSlotTiles S' i (auxiliaryLiftFirstRetainedOwnerFaces Y d') (e k).val) :
    ∃ E : {j : AuxiliaryOldOwnerSlot X d // L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard} ≃
          {j : AuxiliaryOldOwnerSlot Y d' // L ≤ (auxiliaryLiftFirstRetainedSlot Y d' j).ncard},
      ∀ j, let A := auxiliaryLiftFirstRetainedSlot X d j.val
        let B := auxiliaryLiftFirstRetainedSlot Y d' (E j).val
        ∃ (F : A ≃ B) (f : A → ↥RefM) (g : B → ↥RefN),
          (∀ q, (f q).val = auxiliaryOldIncidenceContact U s q.val) ∧
          (∀ q, (g q).val = auxiliaryOldIncidenceContact U s' q.val) ∧
          (∀ q, p (auxiliaryContactReferenceTile U s (f q)) =
            auxiliaryContactReferenceTile U s' (g (F q))) := by
  have source := auxiliaryLiftFirst_ownerSlot_tileReadout U s X d
  have target := auxiliaryLiftFirst_ownerSlot_tileReadout U s' Y d'
  dsimp only at source target
  rw [hi] at source
  rw [hi'] at target
  obtain ⟨a, ha⟩ := source
  obtain ⟨b, hb⟩ := target
  let mapSlot := (a.symm.trans e).trans b
  have slot (j : Set.range (fun q : ↥(auxiliaryLiftFirstRetainedOwnerFaces X d) =>
      auxiliaryOldOwnerSlot X d q.val)) :
      let A := auxiliaryLiftFirstRetainedSlot X d j.val
      let B := auxiliaryLiftFirstRetainedSlot Y d' (mapSlot j).val
      ∃ (F : A ≃ B) (f : A → ↥RefM) (g : B → ↥RefN),
        (∀ q, (f q).val = auxiliaryOldIncidenceContact U s q.val) ∧
        (∀ q, (g q).val = auxiliaryOldIncidenceContact U s' q.val) ∧
        (∀ q, p (auxiliaryContactReferenceTile U s (f q)) =
          auxiliaryContactReferenceTile U s' (g (F q))) := by
    let k := a.symm j
    have hs := ha k
    rw [show a k = j from a.apply_symm_apply j] at hs
    obtain ⟨f, P, hf, hp⟩ := hs
    obtain ⟨g, Q, hg, hq⟩ := hb (e k)
    let tile := (p.injective.injOn.bijOn_image).equiv.trans (Set.equivOfEq (ht k))
    let F := P.trans (tile.trans Q.symm)
    refine ⟨F, f, g, hf, hg, fun q => ?_⟩
    refine (congrArg p (hp q)).trans (Eq.trans ?_ (hq (F q)).symm)
    change p (P q).val = (Q (Q.symm (tile (P q)))).val
    rw [Equiv.apply_symm_apply]
    rfl
  let src (j : AuxiliaryOldOwnerSlot X d) := L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard
  let dst (j : AuxiliaryOldOwnerSlot Y d') := L ≤ (auxiliaryLiftFirstRetainedSlot Y d' j).ncard
  have hlen (j : Set.range (fun q : ↥(auxiliaryLiftFirstRetainedOwnerFaces X d) =>
      auxiliaryOldOwnerSlot X d q.val)) : src j.val ↔ dst (mapSlot j).val := by
    obtain ⟨F, _⟩ := slot j
    change L ≤ _ ↔ L ≤ _
    rw [Set.ncard_congr' F]
  let O := Set.range (fun q : ↥(auxiliaryLiftFirstRetainedOwnerFaces X d) =>
    auxiliaryOldOwnerSlot X d q.val)
  let O' := Set.range (fun q : ↥(auxiliaryLiftFirstRetainedOwnerFaces Y d') =>
    auxiliaryOldOwnerSlot Y d' q.val)
  let sourceLong : {j // src j} ≃ {j : O // src j.val} := {
    toFun j := ⟨⟨j.val, occupied_of_long X d L hL j.val j.property⟩, j.property⟩
    invFun j := ⟨j.val.val, j.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let targetLong : {j // dst j} ≃ {j : O' // dst j.val} := {
    toFun j := ⟨⟨j.val, occupied_of_long Y d' L hL j.val j.property⟩, j.property⟩
    invFun j := ⟨j.val.val, j.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let E := sourceLong.trans ((mapSlot.subtypeEquiv hlen).trans targetLong.symm)
  exact ⟨E, fun j => slot (sourceLong j).val⟩

end
end TiltedIsing.Impl.RG
