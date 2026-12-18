-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativePairedSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarSlotEmbedding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativePairedSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarSlotEmbedding
import Mathlib.Tactic

/-! # Fast field slots in the full native torus patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

private theorem torusFieldChoice_role_of_full {N : ℕ}
    (c : Fin N → Bool) (s : Finset (Fin N)) (j : Fin N) (col : Bool)
    (h : firstTreeChoiceRole c s j = (if col then .fastWhite else .fastBlack)) :
    firstTreeChoiceRole c Finset.univ j = (if col then .fastWhite else .fastBlack) := by
  by_cases hs : j ∈ s
  · simpa [firstTreeChoiceRole, hs] using h
  · cases col <;> simp [firstTreeChoiceRole, hs] at h

private theorem torusFieldChoice_embeddings {N : ℕ} {Z V X : Type*} [Fintype Z]
    (c : Fin N → Bool) (label : Fin N → X) (owner : Fin N → V)
    (w b : Z → X) (v : Z → V) (s : TorusFirstStepBBFChoice c)
    (ew : {l : Fin N // firstTreeChoiceRole c Finset.univ l = .fastBlack} ≃ Z)
    (eb : {l : Fin N // firstTreeChoiceRole c Finset.univ l = .fastWhite} ≃ Z)
    (hw : ∀ i, v (ew i) = owner i.val ∧ w (ew i) = label i.val)
    (hb : ∀ i, v (eb i) = owner i.val ∧ b (eb i) = label i.val) :
    let role := firstTreeChoiceRole c s.val
    let h := s.property
    let q := firstTreeRoleCount role .fastBlack
    ∃ (white black : Fin q ↪ Z),
      (∀ j, v (white j) = owner (firstTreeRoleBlackSlot role h j) ∧
        w (white j) = label (firstTreeRoleBlackSlot role h j)) ∧
      (∀ j, v (black j) = owner (firstTreeRoleWhiteSlot role h j) ∧
        b (black j) = label (firstTreeRoleWhiteSlot role h j)) ∧
      2 * (Fintype.card Z - q) = firstTreeRoleCount role .external := by
  intro role h q
  let full := firstTreeChoiceRole c Finset.univ
  let ws (j : Fin q) : {l : Fin N // full l = .fastBlack} :=
    ⟨firstTreeRoleBlackSlot role h j, torusFieldChoice_role_of_full c s.val _ false
      (firstTreeRoleBlackSlot_role role h j)⟩
  let bs (j : Fin q) : {l : Fin N // full l = .fastWhite} :=
    ⟨firstTreeRoleWhiteSlot role h j, torusFieldChoice_role_of_full c s.val _ true
      (firstTreeRoleWhiteSlot_role role h j)⟩
  have hws : Function.Injective ws := fun _ _ eq =>
    firstTreeRoleBlackSlot_injective role h (congrArg Subtype.val eq)
  have hbs : Function.Injective bs := fun _ _ eq =>
    firstTreeRoleWhiteSlot_injective role h (congrArg Subtype.val eq)
  exact ⟨⟨ew ∘ ws, ew.injective.comp hws⟩, ⟨eb ∘ bs, eb.injective.comp hbs⟩,
    fun j => hw (ws j), fun j => hb (bs j),
    fieldChoice_card_complement c s (Fintype.card_congr ew) (Fintype.card_congr eb)⟩

/-- The actual fast colour blocks embed separately in the original
torus patch. The two complements count exactly the emitted occurrences,
including on the first exceptional endpoint. -/
theorem physicalField_nativeBBFSlots_embed_in_patch
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J)
    (C : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (s : TorusFirstStepBBFChoice
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p) l).2 != 0)) :
    let W := physicalTorusOuterWords p
    let a := firstTreeInputWordFamily W
    let label := firstTreeInputSlotLabel W
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) s.val
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role s.property)
    let patch v := torusEntropyPatches_quotientPatchSupport T (C v).a (C v).b
      (torusFirstTreesInputPattern (p v)) (C v).selected (C v).black_range (C v).white_range
    let q := firstTreeRoleCount role .fastBlack
    let Z := Σ v, Fin (C v).n
    ∃ (white black : Fin q ↪ Z),
      (∀ j, (white j).1 = f.blackVertex j ∧
        ((patch (white j).1).white (white j).2).val.1 =
          rgBerezinCoordinateIndex T (label (firstTreeRoleBlackSlot role s.property j)).1) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        ((patch (black j).1).black (black j).2).val.1 =
          rgBerezinCoordinateIndex T (label (firstTreeRoleWhiteSlot role s.property j)).1) ∧
      2 * (Fintype.card Z - q) = firstTreeRoleCount role .external := by
  intro W a label role f patch q Z
  let N := Fintype.card (FirstTreeInputSlot W)
  let c (l : Fin N) := (label l).2 != 0
  let full := firstTreeChoiceRole c Finset.univ
  obtain ⟨ew,hw⟩ := vacuumTorus_roleFibrePatch p C (Finset.univ : Finset (Fin N)) rfl false
  obtain ⟨eb,hb⟩ := vacuumTorus_roleFibrePatch p C (Finset.univ : Finset (Fin N)) rfl true
  let site (i : Fin N) := rgBerezinCoordinateIndex T (label i).1
  let white (z : Z) := ((patch z.1).white z.2).val.1
  let black (z : Z) := ((patch z.1).black z.2).val.1
  have hW (i : {l : Fin N // full l = .fastBlack}) :
      (ew i).1 = a.owner i.val ∧ white (ew i) = site i.val :=
    ⟨(hw i).1, congrArg Prod.fst (hw i).2⟩
  have hB (i : {l : Fin N // full l = .fastWhite}) :
      (eb i).1 = a.owner i.val ∧ black (eb i) = site i.val :=
    ⟨(hb i).1, congrArg Prod.fst (hb i).2⟩
  exact torusFieldChoice_embeddings c site a.owner white black Sigma.fst s ew eb hW hB

end TiltedIsing.Impl.RG.Packet3

