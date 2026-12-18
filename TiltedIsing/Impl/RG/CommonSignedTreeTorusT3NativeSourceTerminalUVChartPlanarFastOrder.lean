-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingPrimitiveWickOrder

/-! # The fast matrix on the original planar short lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- The zero-image fast covariance on the actual lifted black and white
slots is the original planar matrix in the transported order. -/
theorem physicalFieldRegularFastMatrix_eq_planar_submatrix_of_slots
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m d : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT)
    (h : UVPlaneFastTupleHistory (a.planarLiftEquiv hT u).val.val.val.1) :
    let N := physicalTorusOuterWords a.outer.1
    let P := vacuumBarePlanarWords (a.planarLiftEquiv hT u).val.val.val.1
    let L := firstTreeInputSlotLabel N
    let Lp := firstTreeInputSlotLabel P
    let t := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let p := firstTreeChoiceRole (fun j => !(Lp j).2) h.1.val
    let bs := firstTreeRoleBlackSlot t a.outer.2.1.property
    let ws := firstTreeRoleWhiteSlot t a.outer.2.1.property
    let bp := firstTreeRoleBlackSlot p h.1.property
    let wp := firstTreeRoleWhiteSlot p h.1.property
    let pos x := torusFirstStepModeCoordinates (a.liftedSlot hT u x)
    let plane x := torusFirstStepModeCoordinates (Lp x).1
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    ∀ (F : Fin (Fintype.card (FirstTreeInputSlot N)) ≃ Fin (Fintype.card (FirstTreeInputSlot P)))
      (B W : Fin (firstTreeRoleCount t .fastBlack) → Fin (firstTreeRoleCount p .fastBlack)),
      (∀ j, F (bs j) = bp (B j)) → (∀ j, F (ws j) = wp (W j)) →
      (∀ j, (Lp (F j)).1 = a.liftedSlot hT u j) →
      (fun i j => fast (pos (bs i) - pos (ws j))) =
        (Matrix.of fun i j => fast (plane (bp i) - plane (wp j))).submatrix B W := by
  intro N P L Lp t p bs ws bp wp pos plane fast F B W hB hW hF
  funext i j
  have hb : pos (bs i) = plane (bp (B i)) :=
    congrArg torusFirstStepModeCoordinates
      ((hF (bs i)).symm.trans (congrArg (fun l => (Lp l).1) (hB i)))
  have hw : pos (ws j) = plane (wp (W j)) :=
    congrArg torusFirstStepModeCoordinates
      ((hF (ws j)).symm.trans (congrArg (fun l => (Lp l).1) (hW j)))
  simp only [Matrix.submatrix_apply, Matrix.of_apply, hb, hw]

end TiltedIsing.Impl.RG.Packet3
