-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import Mathlib.Tactic

/-! # The paired fields embed in the complete planar patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

private theorem fieldChoice_colour_of_full {N : ℕ} (label : Fin N → HexVertex)
    (s : Finset (Fin N)) (l : Fin N) (c : Bool)
    (hl : firstTreeChoiceRole (fun l => !(label l).2) s l =
      (if c then .fastWhite else .fastBlack)) :
    firstTreeChoiceRole (fun l => !(label l).2) Finset.univ l =
      (if c then .fastWhite else .fastBlack) := by
  by_cases hm : l ∈ s
  · simpa [firstTreeChoiceRole, hm] using hl
  · cases c <;> simp [firstTreeChoiceRole,hm] at hl

private theorem fieldChoice_card_complement {N : ℕ} (colour : Fin N → Bool)
    (s : TorusFirstStepBBFChoice colour) {Z : Type*} [Fintype Z]
    (hW : firstTreeRoleCount (firstTreeChoiceRole colour Finset.univ) .fastBlack = Fintype.card Z)
    (hB : firstTreeRoleCount (firstTreeChoiceRole colour Finset.univ) .fastWhite = Fintype.card Z) :
    2*(Fintype.card Z-firstTreeRoleCount (firstTreeChoiceRole colour s.val) .fastBlack) =
      firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external := by
  let full := firstTreeChoiceRole colour Finset.univ
  have hFull : firstTreeRoleCount full .external = 0 := by
    unfold firstTreeRoleCount
    letI emptyExternal : IsEmpty {i : Fin N // full i = .external} := ⟨by
      intro ⟨j,hj⟩
      unfold full at hj
      simp only [firstTreeChoiceRole,Finset.mem_univ,ite_true] at hj
      split at hj <;> contradiction⟩
    exact Fintype.card_eq_zero
  have hBal : firstTreeRoleCount full .fastWhite = firstTreeRoleCount full .fastBlack := hB.trans hW.symm
  have hFullCard := Fintype.card_congr (firstTreeBalancedRoleEnum full hBal)
  have hCard := Fintype.card_congr (firstTreeBalancedRoleEnum (firstTreeChoiceRole colour s.val) s.property)
  have hW' : firstTreeRoleCount full .fastBlack = Fintype.card Z := hW
  rw [Fintype.card_fin, Fintype.card_fin, hW', hFull] at hFullCard
  rw [Fintype.card_fin, Fintype.card_fin] at hCard
  omega

private theorem fieldChoice_embeddings {N : ℕ} {Z V : Type*} [Fintype Z]
    (label : Fin N → HexVertex) (owner : Fin N → V) (w b : Z → HexVertex) (v : Z → V)
    (s : TorusFirstStepBBFChoice (fun l => !(label l).2))
    (ew : {l : Fin N // firstTreeChoiceRole (fun l => !(label l).2) Finset.univ l = .fastBlack} ≃ Z)
    (eb : {l : Fin N // firstTreeChoiceRole (fun l => !(label l).2) Finset.univ l = .fastWhite} ≃ Z)
    (hw : ∀ i, v (ew i) = owner i.val ∧ w (ew i) = label i.val)
    (hb : ∀ i, v (eb i) = owner i.val ∧ b (eb i) = label i.val) :
    let role := firstTreeChoiceRole (fun l => !(label l).2) s.val
    let h := s.property
    let k := firstTreeRoleCount role .fastBlack
    ∃ (white black : Fin k ↪ Z),
      (∀ j, v (white j) = owner (firstTreeRoleBlackSlot role h j) ∧
        w (white j) = label (firstTreeRoleBlackSlot role h j)) ∧
      (∀ j, v (black j) = owner (firstTreeRoleWhiteSlot role h j) ∧
        b (black j) = label (firstTreeRoleWhiteSlot role h j)) ∧
      2 * (Fintype.card Z - k) = firstTreeRoleCount role .external := by
  intro role h q
  let full : Fin N → FirstTreeFieldRole := firstTreeChoiceRole (fun l => !(label l).2) Finset.univ
  let wb (j : Fin q) : {l : Fin N // full l = .fastBlack} :=
    ⟨firstTreeRoleBlackSlot role h j,
      fieldChoice_colour_of_full label s.val _ false (firstTreeRoleBlackSlot_role role h j)⟩
  let bb (j : Fin q) : {l : Fin N // full l = .fastWhite} :=
    ⟨firstTreeRoleWhiteSlot role h j,
      fieldChoice_colour_of_full label s.val _ true (firstTreeRoleWhiteSlot_role role h j)⟩
  have hwj : Function.Injective wb := fun _ _ e =>
    firstTreeRoleBlackSlot_injective role h (congrArg Subtype.val e)
  have hbj : Function.Injective bb := fun _ _ e =>
    firstTreeRoleWhiteSlot_injective role h (congrArg Subtype.val e)
  refine ⟨⟨ew ∘ wb,ew.injective.comp hwj⟩,⟨eb ∘ bb,eb.injective.comp hbj⟩,?_,?_,?_⟩
  · exact fun j => hw (wb j)
  · exact fun j => hb (bb j)
  · exact fieldChoice_card_complement (fun l => !(label l).2) s
      (Fintype.card_congr ew) (Fintype.card_congr eb)

/-- A positive-output choice still uses the original selected patches.
Each contracted colour embeds in the complete patch of that colour.
The two complements together contain exactly the outgoing field count.
The statement preserves both the vertex and the original site of every
selected contraction slot. -/
theorem physicalFieldBarePlanar_pairedSlots_embed_in_patch
    {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (fat : Fin k → Bool)
    (s : TorusFirstStepBBFChoice (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2)) :
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) s.val
    let h := s.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let q := firstTreeRoleCount role .fastBlack
    let Z := Σ v, Fin (patch v).1
    ∃ (white black : Fin q ↪ Z),
      (∀ j, (white j).1 = f.blackVertex j ∧
        whiteVertex ((patch (white j).1).2.2.white (white j).2) =
          label (firstTreeRoleBlackSlot role h j)) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        blackVertex ((patch (black j).1).2.2.black (black j).2) =
          label (firstTreeRoleWhiteSlot role h j)) ∧
      2 * (Fintype.card Z - q) = firstTreeRoleCount role .external := by
  intro words a label role h f patch q Z
  let N := Fintype.card (FirstTreeInputSlot words)
  let full : Fin N → FirstTreeFieldRole := firstTreeChoiceRole (fun l => !(label l).2) Finset.univ
  obtain ⟨ew,hw⟩ := vacuumPlanar_roleFibrePatch P L M fat (Finset.univ : Finset (Fin N)) rfl false
  obtain ⟨eb,hb⟩ := vacuumPlanar_roleFibrePatch P L M fat (Finset.univ : Finset (Fin N)) rfl true
  let w (z : Z) := whiteVertex ((patch z.1).2.2.white z.2)
  let b (z : Z) := blackVertex ((patch z.1).2.2.black z.2)
  have hW (i : {l : Fin N // full l = .fastBlack}) :
      (ew i).1 = a.owner i.val ∧ w (ew i) = label i.val := hw i
  have hB (i : {l : Fin N // full l = .fastWhite}) :
      (eb i).1 = a.owner i.val ∧ b (eb i) = label i.val := hb i
  exact fieldChoice_embeddings label a.owner w b Sigma.fst s ew eb hW hB

end TiltedIsing.Impl.RG.Packet3

