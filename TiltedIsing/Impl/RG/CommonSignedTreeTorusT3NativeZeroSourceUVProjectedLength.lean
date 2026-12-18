-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrdinary
import Mathlib.Tactic

/-! # Transport of the selected-line length test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem uvSelectedOccurrences_eq_ofFn
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    {a : GaussianOccurrenceFamily V n} {c : Fin n → Bool}
    (h : TorusFirstStepBBFCoordinateIndex (d := 0) a c) :
    let role := firstTreeChoiceRole c h.1.val
    let b := firstTreeRoleBlackSlot role h.1.property
    let w := firstTreeRoleWhiteSlot role h.1.property
    let i := h.2.2.1.val
    physicalT3NativeUVSelectedOccurrences h = List.ofFn
      (fun l => (b (jetKernelOneStepHistoryBlackEmbedding i l),
        w (jetKernelOneStepHistoryWhiteEmbedding i l))) := by
  intro role b w i
  unfold physicalT3NativeUVSelectedOccurrences
  apply List.ext_getElem
  · simp only [List.length_zipWith, contractionHistoryBlack_length, contractionHistoryWhite_length,
      min_self, List.length_ofFn]
  · intro j hj hj'
    simp only [List.getElem_zipWith, List.getElem_ofFn, jetKernelOneStepHistoryBlackEmbedding,
      jetKernelOneStepHistoryWhiteEmbedding, Function.Embedding.coeFn_mk, List.get_eq_getElem,
      Fin.coe_cast]
    rfl

/-- The sum of native planar selected-line lengths is unchanged by the
quotient occurrence order on an embedded lift. The equality uses the
actual ordered slot positions, including multiplicities. The endpoint
contribution can therefore use the same transported reference lengths
on both sides of the winding split. -/
theorem physicalT3_nativeUVProjectedLength_eq_of_selectedOccurrences
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {p : Fin (k+1) → TorusFirstTreesInput T J} {P : Fin (k+1) → TorusFirstTreesPlanarInput}
    (h : VacuumTorusTupleHistory p) (H : VacuumBarePlanarHistory P)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords p))) → HexCoord) :
    let A := vacuumBarePlanarWords P
    let lab := firstTreeInputSlotLabel A
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
    let bs := firstTreeRoleBlackSlot role h.1.property
    let ws := firstTreeRoleWhiteSlot role h.1.property
    let i := h.2.2.1.val
    (physicalT3NativeUVSelectedOccurrences H).map (fun z => ((lab z.1).1, (lab z.2).1)) =
      (physicalT3NativeUVSelectedOccurrences h).map (fun z => (x z.1, x z.2)) →
    (∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement P H l))) =
      ∑ l, momentumNorm (rgIntegerDisplacement
        (x (bs (jetKernelOneStepHistoryBlackEmbedding i l)) -
          x (ws (jetKernelOneStepHistoryWhiteEmbedding i l)))) := by
  intro A lab label role bs ws i hpos
  let length (z : HexCoord × HexCoord) := momentumNorm (rgIntegerDisplacement
    (torusFirstStepModeCoordinates z.1 - torusFirstStepModeCoordinates z.2))
  have hLength := congrArg (fun L : List (HexCoord × HexCoord) => (L.map length).sum) hpos
  simp only [uvSelectedOccurrences_eq_ofFn, List.map_ofFn, Function.comp_apply,
    List.sum_ofFn] at hLength
  simp only [physicalT3NativeUVPlanarDisplacement, length] at hLength ⊢
  convert hLength using 2
  · rfl
  · unfold momentumNorm rgIntegerDisplacement torusFirstStepModeCoordinates
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
      Int.cast_neg]
    congr 1
    ring

end TiltedIsing.Impl.RG.Packet3
