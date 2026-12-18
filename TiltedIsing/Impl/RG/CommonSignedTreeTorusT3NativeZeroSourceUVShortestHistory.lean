-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootedHistoryFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVHistorySplit
import Mathlib.Tactic

/-! # Exhausting short lifts with the shortest selected-line representatives -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

noncomputable section

/-- For a pinned original quotient history, any short lift is the lift
of the shortest selected-line representatives. It embeds the complete
translated endpoint footprint. Each black-white displacement on that
lift, including residual entries, lies within the quarter systole. -/
theorem physicalT3_nativeUVShortestHistory_of_slotLifts
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {p : Fin (k+1) → TorusFirstTreesInput T J}
    (ref : Fin (k+1) → RGPlanarPattern) (h : VacuumTorusTupleHistory p)
    (root : Fin (k+1)) (t : rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let word := physicalTorusOuterWords p
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
    (∀ l, (x l, decide ((label l).2 = 0)) ∈ rgPlanarPatternSupportFinset (ref (slot l).1)) →
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.1.val
    let bs := firstTreeRoleBlackSlot role h.1.property
    let ws := firstTreeRoleWhiteSlot role h.1.property
    let U := {u : Fin (k+1) → Γ // u root = t}
    let pos (u : U) l := x l + (u.val (slot l).1).val
    let len (u : U) := physicalT3NativeUVLiftedHistoryLength
      (fun v => .inl (ref v)) h (pos u)
    let cutoff := vacuumTreeSystole T / 4
    ∃ u₀ : U,
      (∀ u, len u₀ ≤ len u) ∧
      (∀ u, len u < cutoff ↔ u = u₀ ∧ len u₀ < cutoff) ∧
      (len u₀ = (∑ v, vacuumInputConnectingLength (.inl (ref v))) +
        ∑ l, let i := h.2.2.1.val
          let d := x (bs (jetKernelOneStepHistoryBlackEmbedding i l)) -
            x (ws (jetKernelOneStepHistoryWhiteEmbedding i l))
          momentumNorm (rgIntegerDisplacement (d + (vacuumTreeShortestShift Γ d).val))) ∧
      ∀ u, len u < cutoff →
        Set.InjOn (QuotientAddGroup.mk' Γ)
          (physicalT3NativeUVPlanarCells
            (fun v => .inl (firstBulkTranslatePattern (u.val v).val (ref v))) : Set HexCoord) ∧
        ∀ a b, momentumNorm (rgIntegerDisplacement
          (torusFirstStepModeCoordinates (pos u (bs a)) - torusFirstStepModeCoordinates (pos u (ws b)))) ≤
          cutoff := by
  intro Γ word slot label x hx role bs ws U pos len cutoff
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.1.property)
  let tree := h.2.1.val
  let hist := h.2.2.1.val
  let black l := jetKernelOneStepHistoryBlackEmbedding hist l
  let white l := jetKernelOneStepHistoryWhiteEmbedding hist l
  let left l := f.blackVertex (black l)
  let right l := f.whiteVertex (white l)
  have hComp : ContractionHistoryCompatible tree.toList f.blackVertex f.whiteVertex hist :=
    (Finset.mem_filter.mp h.2.2.1.property).2
  have hEnds l : s(left l, right l) = s((tree.toList.get l).1.1, (tree.toList.get l).1.2) :=
    contractionHistoryCompatible_get tree.toList f.blackVertex f.whiteVertex hist hComp l
  let e := vacuumPinnedLineLiftEquiv tree h.2.1.property left root t
  let d l := x (bs (black l)) - x (ws (white l))
  let internal v := vacuumInputConnectingLength (.inl (ref v))
  have he (u : U) (l : Fin tree.toList.length) :
      d l + (e u l).val = pos u (bs (black l)) - pos u (ws (white l)) := by
    rw [show e u l = u.val (left l) - u.val (right l) from
      vacuumPinnedLineLiftEquiv_apply tree h.2.1.property left right hEnds root t u l]
    change x (bs (black l)) - x (ws (white l)) + ((u.val (left l)).val - (u.val (right l)).val) =
      (x (bs (black l)) + (u.val (left l)).val) - (x (ws (white l)) + (u.val (right l)).val)
    abel
  let u₀ := e.symm fun l => vacuumTreeShortestShift Γ (d l)
  have geo := vacuumPinnedLineLift_lengthSplit T e d internal
    (fun _ => vacuumInputConnectingLength_nonneg _) cutoff 0 le_rfl le_rfl
  dsimp only at geo
  simp only [he] at geo
  refine ⟨u₀, geo.1, geo.2.1, ?_, ?_⟩
  · change (∑ v, internal v) + (∑ l, momentumNorm (rgIntegerDisplacement
        (pos u₀ (bs (black l)) - pos u₀ (ws (white l))))) =
      (∑ v, internal v) + ∑ l, momentumNorm
        (rgIntegerDisplacement (d l + (vacuumTreeShortestShift Γ (d l)).val))
    simp only [← he, u₀, Equiv.apply_symm_apply]
  intro u hu
  let B a : HexVertex := (x (bs a), decide ((label (bs a)).2 = 0))
  let W a : HexVertex := (x (ws a), decide ((label (ws a)).2 = 0))
  have hB a : B a ∈ rgPlanarPatternSupportFinset (ref (f.blackVertex a)) := hx (bs a)
  have hW a : W a ∈ rgPlanarPatternSupportFinset (ref (f.whiteVertex a)) := hx (ws a)
  exact physicalT3_nativeUV_shortFootprint T (fun v => (ref v,false)) (fun v => (u.val v).val)
    tree h.2.1.property f.blackVertex f.whiteVertex hist hComp root B W hB hW hu

end

end TiltedIsing.Impl.RG.Packet3
