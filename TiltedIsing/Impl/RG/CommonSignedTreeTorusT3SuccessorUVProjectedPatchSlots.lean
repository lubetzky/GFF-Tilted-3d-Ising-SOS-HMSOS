-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarSlotEmbedding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarTransport
import Mathlib.Tactic

/-! # Source-free ordered slots on the projected UV pressure patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Embed the original residual blocks into the pressure patch of an
embedded planar primitive. This uses the same ordered fast slots and
the same lifted positions as the principal covariance. The complement
counts every emitted occurrence, including those designated in the
upper contraction. -/
theorem physicalT3_uvProjectedPatch_pairedSlots
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n)
    (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (h.1 v).map id Subtype.val = (P v).project T (hi v))
    (o : X[T] → HexCoord)
    (ho : ∀ v x, x ∈ (P v).support → o (x.1 : X[T]) = x.1)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin k → Bool) :
    let words := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let bs := firstTreeRoleBlackSlot role h.2.1.property
    let ws := firstTreeRoleWhiteSlot role h.2.1.property
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let q := firstTreeRoleCount role .fastBlack
    let Z := Σ v, Fin (patch v).1
    ∃ (white black : Fin q ↪ Z),
      (∀ a, (white a).1 = f.blackVertex a ∧
        (patch (white a).1).2.2.white (white a).2 = o (rgBerezinCoordinateIndex T (label (bs a)).1)) ∧
      (∀ a, (black a).1 = f.whiteVertex a ∧
        (patch (black a).1).2.2.black (black a).2 = o (rgBerezinCoordinateIndex T (label (ws a)).1)) ∧
      2 * (Fintype.card Z - q) = firstTreeRoleCount role .external := by
  intro words label role f bs ws patch q Z
  let words₀ := vacuumBarePlanarWords P
  let label₀ := firstTreeInputSlotLabel words₀
  let colour l := (label l).2 != 0
  let colour₀ l := !(label₀ l).2
  obtain ⟨e, he⟩ := vacuumPlanar_regularProjection_originalPositions h.1 P hi hp
  have hcolour l : colour₀ (e l) = colour l := by
    have hl : (label₀ (e l)).2 = decide ((label l).2 = 0) := (he l).2.2.1
    change (!(label₀ (e l)).2) = ((label l).2 != 0)
    rw [hl]
    by_cases hc : (label l).2 = 0 <;> simp [hc]
  obtain ⟨choice, hChoice⟩ := physicalField_choiceEmbedding_of_slotEquiv colour colour₀ e hcolour
  obtain ⟨B,W,external,hB,hW,_⟩ := hChoice h.2.1
  obtain ⟨white,black,hwhite,hblack,hcount⟩ :=
    physicalFieldBarePlanar_pairedSlots_embed_in_patch P L M fat (choice h.2.1)
  let role₀ := firstTreeChoiceRole colour₀ (choice h.2.1).val
  let a₀ := firstTreeInputWordFamily words₀
  let bs₀ := firstTreeRoleBlackSlot role₀ (choice h.2.1).property
  let ws₀ := firstTreeRoleWhiteSlot role₀ (choice h.2.1).property
  have hbw (a : Fin q) : bs₀ (B a) = e (bs a) := (hB a).symm
  have hwb (a : Fin q) : ws₀ (W a) = e (ws a) := (hW a).symm
  have hlift (l : Fin (Fintype.card (FirstTreeInputSlot words))) :
      (label₀ (e l)).1 = o (rgBerezinCoordinateIndex T (label l).1) := by
    rw [← (he l).2.1]
    exact (ho _ _ (he l).2.2.2).symm
  refine ⟨B.toEmbedding.trans white, W.toEmbedding.trans black, fun a => ?_, fun a => ?_, ?_⟩
  · have ha := hwhite (B a)
    change (white (B a)).1 = a₀.owner (bs₀ (B a)) ∧
      whiteVertex ((patch (white (B a)).1).2.2.white (white (B a)).2) = label₀ (bs₀ (B a)) at ha
    rw [hbw] at ha
    exact ⟨ha.1.trans (he (bs a)).1, (congrArg Prod.fst ha.2).trans (hlift (bs a))⟩
  · have ha := hblack (W a)
    change (black (W a)).1 = a₀.owner (ws₀ (W a)) ∧
      blackVertex ((patch (black (W a)).1).2.2.black (black (W a)).2) = label₀ (ws₀ (W a)) at ha
    rw [hwb] at ha
    exact ⟨ha.1.trans (he (ws a)).1, (congrArg Prod.fst ha.2).trans (hlift (ws a))⟩
  · have hq : q = firstTreeRoleCount role₀ .fastBlack := by
      simpa only [Fintype.card_fin] using Fintype.card_congr B
    have hExt : firstTreeRoleCount role .external = firstTreeRoleCount role₀ .external := by
      simpa only [Fintype.card_fin] using Fintype.card_congr external
    rw [hq, hExt]
    exact hcount

end TiltedIsing.Impl.RG.Packet3
