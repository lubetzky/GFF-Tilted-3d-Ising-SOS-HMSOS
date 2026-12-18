-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarFastOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickCountedScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickCountedSign
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWickRoleVertices

/-! # The signed fast scalar in the original planar chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Identify the zero-image BBF scalar in torus occurrence order with
the original planar scalar on the transported signed history. -/
theorem physicalFieldRegularPlanarScalar_eq_original_of_slots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (v : LiquidHoneycombWeights)
    {E : Finset CoefficientRgEdge} {k m d : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT) :
    let U := (a.planarLiftEquiv hT u).val.val
    let N := physicalTorusOuterWords a.outer.1
    let P := vacuumBarePlanarWords U.val.1
    let X := firstTreeInputWordFamily N
    let Y := firstTreeInputWordFamily P
    let L := firstTreeInputSlotLabel N
    let Lp := firstTreeInputSlotLabel P
    let r := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let hr := a.outer.2.1.property
    let hN := a.outer.2.2.2.1.val
    let z := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹
    let C i j := physicalVacuumNativeLatticeRow S.family S.member O 0
      (torusFirstStepModeCoordinates (a.liftedSlot hT u (firstTreeRoleBlackSlot r hr i)) -
        torusFirstStepModeCoordinates (a.liftedSlot hT u (firstTreeRoleWhiteSlot r hr j)))
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ v (U.val.1 i)
      (sourceAllocatedDirections a.1 (vacuumLiftedSourceEdge T (Subtype.val ∘ word) U.val.2) i)
    ∀ (h : UVPlaneFastTupleHistory U.val.1)
      (F : Fin (Fintype.card (FirstTreeInputSlot N)) ≃ Fin (Fintype.card (FirstTreeInputSlot P))),
      let s := firstTreeChoiceRole (fun j => !(Lp j).2) h.1.val
      let hs := h.1.property
      ∀ (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount s .fastBlack))
        (A : Fin (firstTreeRoleCount r .external) ≃ Fin (firstTreeRoleCount s .external)),
      (∀ j, F (firstTreeRoleBlackSlot r hr j) = firstTreeRoleBlackSlot s hs (B j)) →
      (∀ j, F (firstTreeRoleWhiteSlot r hr j) = firstTreeRoleWhiteSlot s hs (W j)) →
      (∀ j, F (firstTreeRoleExternalSlot r hr j) = firstTreeRoleExternalSlot s hs (A j)) →
      (∀ j, Y.owner (F j) = X.owner j ∧ (Lp (F j)).1 = a.liftedSlot hT u j) →
      (∀ {q n : ℕ} (e : Fin (q+q+n) ≃ Fin (Fintype.card (FirstTreeInputSlot N)))
        (f : Fin (q+q+n) ≃ Fin (Fintype.card (FirstTreeInputSlot P))),
        (firstTreeOccurrenceRelabel X e).wickSign = (Equiv.Perm.sign (e.trans (F.trans f.symm)) : ℂ) *
          (firstTreeOccurrenceRelabel Y f).wickSign) →
      h.2.1.val = a.outer.2.2.1.val →
      contractionHistoryBlack h.2.2.val = (contractionHistoryBlack hN).map B →
      contractionHistoryWhite h.2.2.val = (contractionHistoryWhite hN).map W →
      let hn := (Fintype.card_fin _).symm.trans ((Fintype.card_congr A).trans (Fintype.card_fin _))
      let f := firstTreeOccurrenceRelabel X (firstTreeBalancedRoleEnum r hr)
      outerBBFProduct a.outer.2.2.1.val f.blackVertex f.whiteVertex hN
          (z * f.wickSign * (contractionHistorySign hN : ℂ)) amp C =
        (Equiv.Perm.sign (A.trans (finCongr hn.symm)) : ℂ) *
          physicalFieldBarePlanarBBFFactor D β ξ v G S O (r := k) (m := m)
            (Subtype.val ∘ word) a.1 U h := by
  intro U N P X Y L Lp r hr hN z C amp h F s hs B W A hB hW hA hF hWick hTree hBlack hWhite hn f
  have hq : firstTreeRoleCount r .fastBlack = firstTreeRoleCount s .fastBlack := by
    simpa only [Fintype.card_fin] using Fintype.card_congr B
  let g := firstTreeOccurrenceRelabel Y (firstTreeBalancedRoleEnum s hs)
  let M : Matrix (Fin (firstTreeRoleCount s .fastBlack)) _ ℂ := fun i j =>
    physicalVacuumNativeLatticeRow S.family S.member O 0
      (torusFirstStepModeCoordinates (Lp (firstTreeRoleBlackSlot s hs i)).1 -
        torusFirstStepModeCoordinates (Lp (firstTreeRoleWhiteSlot s hs j)).1)
  have hM : C = M.submatrix B W :=
    physicalFieldRegularFastMatrix_eq_planar_submatrix_of_slots hT G S O a u h
      F B W hB hW (fun j => (hF j).2)
  obtain ⟨hb, hw⟩ := physicalT3_wickVertices_eq_of_roleSlots X Y r s hr hs F
    (fun j => (hF j).1) B W hB hW
  have hSign := physicalT3_wickSign_eq_of_roleSlots X Y r s hr hs F B W A hB hW hA hq hn
    (hWick _ _)
  rw [hM]
  exact physicalT3_outerBBFProduct_reindex_of_countedSlots f g hq hn B W A hb hw
    M _ _ hTree hN h.2.2.val hBlack hWhite z amp hSign

end TiltedIsing.Impl.RG.Packet3
