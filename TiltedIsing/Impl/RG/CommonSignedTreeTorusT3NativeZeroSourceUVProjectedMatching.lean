-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedNonempty
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularLift
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # Matching signed ultraviolet rows at the same length cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- A quotient occurrence has one coordinate in its owner's embedded
support. Under independent period shifts these same coordinates lift the
whole occurrence word, independently of the contraction history. -/
theorem physicalT3_nativeUVSlotLifts_of_projection
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v)) :
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    let owner j := (firstTreeInputSlotEnum words j).1
    let IsLift (R : Fin k → TorusFirstTreesPlanarInput)
        (x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord) :=
      ∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 ∧
        (x j, decide ((label j).2 = 0)) ∈ ((R (owner j)).support : Set HexVertex)
    ∃ x, IsLift P x ∧ (∀ x', IsLift P x' → x' = x) ∧
      ∀ u : Fin k → rgPeriodLattice T.basis,
        IsLift (fun v => lastModeUVTranslateInput (u v).val (P v))
          (fun j => x j + (u (owner j)).val) := by
  intro words label owner IsLift
  obtain ⟨e,he⟩ := vacuumPlanar_regularProjection_originalPositions p P hi hproj
  let lab := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let x j := (lab (e j)).1
  have hx : IsLift P x := by
    intro j
    obtain ⟨_,hSite,hCol,hMem⟩ := he j
    exact ⟨hSite, hCol ▸ hMem⟩
  refine ⟨x, hx, ?_, ?_⟩
  · intro y hy
    funext j
    exact congrArg Prod.fst (hi (owner j) (hy j).2 (hx j).2
      (Prod.ext ((hy j).1.trans (hx j).1.symm) rfl))
  · intro u j
    have h : QuotientAddGroup.mk' (rgPeriodLattice T.basis) (u (owner j)).val = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (u (owner j)).property
    refine ⟨?_, ?_⟩
    · change QuotientAddGroup.mk' (rgPeriodLattice T.basis) (x j + (u (owner j)).val) = _
      rw [map_add, h, add_zero]
      exact (hx j).1
    · change (x j + (u (owner j)).val, decide ((label j).2 = 0)) ∈
        (lastModeUVTranslateInput (u (owner j)).val (P (owner j))).support
      rw [lastModeUVTranslateInput_support]
      exact Finset.mem_image.mpr ⟨_, (hx j).2, rfl⟩

/-- On each embedded ordinary lift the full signed history bijection
preserves the length test using the same internal reference trees.
The empty history fibre is covered as well. -/
theorem physicalT3_nativeUVProjectedRows_eq_planar_with_length
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weight : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (ref : Fin (k+1) → TorusFirstTreesPlanarInput) :
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 ∧
        (x j, decide ((label j).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words j).1).support : Set HexVertex)) →
    let intern := ∑ v, vacuumInputConnectingLength (ref v)
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ weight (P v) []
    ∃ e : VacuumTorusTupleHistory p ≃ VacuumBarePlanarHistory P, ∀ h,
      let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
      let g := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role h.1.property)
      let bs := firstTreeRoleBlackSlot role h.1.property
      let ws := firstTreeRoleWhiteSlot role h.1.property
      let i := h.2.2.1.val
      let C a b := line (torusFirstStepModeCoordinates (x (bs a)) -
        torusFirstStepModeCoordinates (x (ws b)))
      (e h).2.1 = h.2.1 ∧
      (outerBBFProduct h.2.1.val g.blackVertex g.whiteVertex i
        (physicalVacuumOrderSign 0 ⟨p, h⟩) amp C =
        physicalT3NativeUVPlanarRow D β ξ weight line P (e h)) ∧
      (intern + ∑ l, momentumNorm
        (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement P (e h) l))) =
        intern + ∑ l, momentumNorm (rgIntegerDisplacement
          (x (bs (jetKernelOneStepHistoryBlackEmbedding i l)) -
            x (ws (jetKernelOneStepHistoryWhiteEmbedding i l)))) := by
  classical
  intro words label x hx intern amp
  by_cases hTorus : Nonempty (VacuumTorusTupleHistory p)
  · obtain ⟨h₀⟩ := hTorus
    obtain ⟨e,he⟩ := physicalT3_nativeUVProjectedRows_eq_planar D β ξ weight line p P hi hproj h₀ x hx
    refine ⟨e, ?_⟩
    intro h role g bs ws i C
    exact ⟨(he h).1, (he h).2.1, congrArg (intern + ·)
      (physicalT3_nativeUVProjectedLength_eq_of_selectedOccurrences h (e h) x (he h).2.2)⟩
  · letI emptyTorus : IsEmpty (VacuumTorusTupleHistory p) := ⟨fun h => hTorus ⟨h⟩⟩
    letI emptyPlanar : IsEmpty (VacuumBarePlanarHistory P) :=
      ⟨fun H => hTorus (physicalT3_nativeUVTorusHistory_nonempty_of_planar p P hi hproj H)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun h => isEmptyElim h⟩

end TiltedIsing.Impl.RG.Packet3
