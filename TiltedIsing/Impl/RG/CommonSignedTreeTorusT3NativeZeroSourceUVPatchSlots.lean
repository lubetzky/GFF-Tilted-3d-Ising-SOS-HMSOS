-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRoles
import Mathlib.Tactic

/-! # Entropy patch slots of the source-free native UV history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The native unmarked history uses every input slot. The projected
colour blocks enumerate the selected patch slots of the planar reference,
with their original owners. Any reference position on that endpoint with
the correct quotient position and colour is the same lifted position. -/
theorem physicalT3_nativeUVPairedSlots
    {T : RGTorusShape} {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v))
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (k+1) → Bool) :
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let q := firstTreeRoleCount role .fastBlack
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slots l).1).support : Set HexVertex)) →
      ∃ (white black : Fin q ≃ Σ v, Fin (patch v).1),
        (∀ j, (white j).1 = f.blackVertex j ∧
          (patch (white j).1).2.2.white (white j).2 = x (bs j)) ∧
        (∀ j, (black j).1 = f.whiteVertex j ∧
          (patch (black j).1).2.2.black (black j).2 = x (ws j)) := by
  intro word slots label role f bs ws patch q x hx
  let la := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let qf := firstTreeInputWordFamily word
  let a₀ := firstTreeInputWordFamily (vacuumBarePlanarWords P)
  obtain ⟨choice, hChoice, E, hE, B, W, hB, hW⟩ :=
    vacuumPlanar_regularProjection_colourBlocks i.1 P hi hproj i.2
  let ra := firstTreeChoiceRole (fun l => !(la l).2) choice.val
  let ba := choice.property
  let Wa := firstTreeRoleFibreEnum ra .fastBlack rfl
  let Ba := firstTreeRoleFibreEnum ra .fastWhite ba
  obtain ⟨ew, hw⟩ := vacuumPlanar_roleFibrePatch P L M fat choice.val hChoice false
  obtain ⟨eb, hb⟩ := vacuumPlanar_roleFibrePatch P L M fat choice.val hChoice true
  let ew' := B.trans (Wa.trans ew)
  let eb' := W.trans (Ba.trans eb)
  have hwSlot (j : Fin q) : (Wa (B j)).val = E (bs j) := by
    rw [hB]
    simp [Wa, firstTreeRoleBlackSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
      Equiv.sigmaFiberEquiv]
    rfl
  have hbSlot (j : Fin q) : (Ba (W j)).val = E (ws j) := by
    rw [hW]
    simp only [firstTreeRoleWhiteSlot, firstTreeBalancedRoleEnum, Equiv.trans_apply,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inl, Sum.map_inr]
    rfl
  have hslot (l : Fin (Fintype.card (FirstTreeInputSlot word))) : (la (E l)).1 = x l := by
    have hq : quotientHex (rgPeriodLattice T.basis) (la (E l)) =
        quotientHex (rgPeriodLattice T.basis) (x l, decide ((label l).2 = 0)) :=
      Prod.ext ((hE l).2.1.trans (hx l).1.symm) (hE l).2.2.1
    exact congrArg Prod.fst (hi (qf.owner l) (hE l).2.2.2 (hx l).2 hq)
  refine ⟨ew', eb', fun j => ?_, fun j => ?_⟩
  · have hwj : (ew' j).1 = a₀.owner (E (bs j)) ∧
        whiteVertex ((patch (ew' j).1).2.2.white (ew' j).2) = la (E (bs j)) := by
      simpa only [ew', Equiv.trans_apply, hwSlot, vacuumPlanarPatchSite, Bool.false_eq_true, ite_false]
        using hw (Wa (B j))
    exact ⟨hwj.1.trans (hE (bs j)).1,
      (congrArg Prod.fst hwj.2).trans (hslot (bs j))⟩
  · have hbj : (eb' j).1 = a₀.owner (E (ws j)) ∧
        blackVertex ((patch (eb' j).1).2.2.black (eb' j).2) = la (E (ws j)) := by
      simpa only [eb', Equiv.trans_apply, hbSlot, vacuumPlanarPatchSite, ite_true]
        using hb (Ba (W j))
    exact ⟨hbj.1.trans (hE (ws j)).1,
      (congrArg Prod.fst hbj.2).trans (hslot (ws j))⟩

end TiltedIsing.Impl.RG.Packet3
