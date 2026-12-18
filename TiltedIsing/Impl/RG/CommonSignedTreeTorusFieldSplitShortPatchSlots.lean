-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarSlotEmbedding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularLift
import Mathlib.Tactic

/-! # The two fast blocks in the complete regular lift patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

/-- The projected short patch keeps every original slot. The two
removed fast-colour complements count the emitted slots exactly. The
embeddings preserve the selected endpoint and its reference position. -/
theorem physicalField_regularPairedSlots_embed_in_patch
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (k+1) → Bool) :
    let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let i := a.outer
    let words := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let x := a.referenceSlot hT
    let patch v := vacuumPlanarInputPatch L M (fat v) (R.endpoint v)
    let q := firstTreeRoleCount role .fastBlack
    let Z := Σ v, Fin (patch v).1
    ∃ (white black : Fin q ↪ Z),
      (∀ j, (white j).1 = f.blackVertex j ∧
        (patch (white j).1).2.2.white (white j).2 = x (bs j)) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        (patch (black j).1).2.2.black (black j).2 = x (ws j)) ∧
      2 * (Fintype.card Z - q) = firstTreeRoleCount role .external := by
  classical
  intro R i words label role f bs ws x patch q Z
  let P := R.endpoint
  let A := vacuumBarePlanarWords P
  let la := firstTreeInputSlotLabel A
  let cw l := (label l).2 != 0
  let ca l := !(la l).2
  obtain ⟨E₀,hE⟩ := vacuumPlanar_regularProjection_originalPositions i.1 P R.embedded R.projects
  have hc l : ca (E₀ l) = cw l := by
    have hcolour : (la (E₀ l)).2 = decide ((label l).2 = 0) := (hE l).2.2.1
    change (!(la (E₀ l)).2) = ((label l).2 != 0)
    rw [hcolour]
    by_cases h : (label l).2 = 0 <;> simp [h]
  obtain ⟨choice,hChoice⟩ := physicalField_choiceEmbedding_of_slotEquiv cw ca E₀ hc
  obtain ⟨B,W,external,hB,hW,_⟩ := hChoice i.2.1
  obtain ⟨white,black,hwhite,hblack,hcount⟩ :=
    physicalFieldBarePlanar_pairedSlots_embed_in_patch P L M fat (choice i.2.1)
  let ra := firstTreeChoiceRole ca (choice i.2.1).val
  let a₀ := firstTreeInputWordFamily A
  let b₀ := firstTreeRoleBlackSlot ra (choice i.2.1).property
  let w₀ := firstTreeRoleWhiteSlot ra (choice i.2.1).property
  have hwSlot (j : Fin q) : b₀ (B j) = E₀ (bs j) := (hB j).symm
  have hbSlot (j : Fin q) : w₀ (W j) = E₀ (ws j) := (hW j).symm
  have hslot (l : Fin (Fintype.card (FirstTreeInputSlot words))) : (la (E₀ l)).1 = x l := by
    have h := (physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i P R.embedded R.projects).choose_spec 0
    have hx := h.1 l
    have ht (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
      rw [lastModeUVTranslateInput_support]
      have hz : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
      rw [hz,Finset.image_id]
    have hx' : ((x l : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P ((firstTreeInputWordFamily words).owner l)).support : Set HexVertex) := by
      simp only [Pi.zero_apply, AddSubgroup.coe_zero, add_zero, ht] at hx
      exact hx
    have hq : quotientHex (rgPeriodLattice T.basis) (la (E₀ l)) =
        quotientHex (rgPeriodLattice T.basis) (x l, decide ((label l).2 = 0)) :=
      Prod.ext ((hE l).2.1.trans hx'.1.symm) (hE l).2.2.1
    exact congrArg Prod.fst (R.embedded _ (hE l).2.2.2 hx'.2 hq)
  refine ⟨B.toEmbedding.trans white, W.toEmbedding.trans black,fun j => ?_,fun j => ?_,?_⟩
  · have he := hwhite (B j)
    change (white (B j)).1 = a₀.owner (b₀ (B j)) ∧
      whiteVertex ((patch (white (B j)).1).2.2.white (white (B j)).2) = la (b₀ (B j)) at he
    exact ⟨he.1.trans ((congrArg a₀.owner (hwSlot j)).trans (hE (bs j)).1),
      (congrArg Prod.fst he.2).trans
        ((congrArg (fun t => (la t).1) (hwSlot j)).trans (hslot (bs j)))⟩
  · have he := hblack (W j)
    change (black (W j)).1 = a₀.owner (w₀ (W j)) ∧
      blackVertex ((patch (black (W j)).1).2.2.black (black (W j)).2) = la (w₀ (W j)) at he
    exact ⟨he.1.trans ((congrArg a₀.owner (hbSlot j)).trans (hE (ws j)).1),
      (congrArg Prod.fst he.2).trans
        ((congrArg (fun t => (la t).1) (hbSlot j)).trans (hslot (ws j)))⟩
  · have hq : q = firstTreeRoleCount ra .fastBlack := by
      simpa only [Fintype.card_fin] using Fintype.card_congr B
    have he : firstTreeRoleCount role .external = firstTreeRoleCount ra .external := by
      simpa only [Fintype.card_fin] using Fintype.card_congr external
    rw [hq,he]
    exact hcount

end TiltedIsing.Impl.RG.Packet3

