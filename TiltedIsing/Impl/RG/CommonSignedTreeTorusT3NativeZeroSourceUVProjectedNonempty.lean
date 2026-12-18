-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedRow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVBalancedHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVHistoryEquiv
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRoles
import Mathlib.Tactic

/-! # Exhaustion of projected vacuum history fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- On an embedded tuple, a planar vacuum history gives a compatible
vacuum history on the original quotient occurrence carrier. This lets
the signed correspondence start with any quotient history when that
carrier is nonempty, and eliminates the empty fibre on both sides. -/
theorem physicalT3_nativeUVTorusHistory_nonempty_of_planar
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (H : VacuumBarePlanarHistory P) : Nonempty (VacuumTorusTupleHistory p) := by
  classical
  let A := vacuumBarePlanarWords P
  let Q := physicalTorusOuterWords p
  let a := firstTreeInputWordFamily A
  let q := firstTreeInputWordFamily Q
  let la := firstTreeInputSlotLabel A
  let lq := firstTreeInputSlotLabel Q
  let ca j := !(la j).2
  let cq j := ((lq j).2 != 0)
  let ra := firstTreeChoiceRole ca H.1.val
  let rq := firstTreeChoiceRole cq Finset.univ
  obtain ⟨E,hE⟩ := vacuumPlanar_regularProjection_originalPositions p P hi hproj
  have hroles j : ra (E j) = rq j := by
    have hc : ca (E j) = cq j := by
      change (!(la (E j)).2) = ((lq j).2 != 0)
      rw [(hE j).2.2.1, vacuumPlanar_neg_colourIndex]
    unfold ra rq
    rw [vacuumPlanar_bbfVacuumChoice_eq_univ H]
    simp only [firstTreeChoiceRole, Finset.mem_univ, ite_true, hc]
  have hCount c : firstTreeRoleCount rq c = firstTreeRoleCount ra c :=
    vacuumPlanar_roleCount_eq_of_reindex rq ra E hroles c
  let hbal : firstTreeRoleCount rq .fastWhite = firstTreeRoleCount rq .fastBlack :=
    (hCount _).trans (H.1.property.trans (hCount _).symm)
  let choice : TorusFirstStepBBFChoice cq := ⟨Finset.univ, hbal⟩
  let Q' := firstTreeOccurrenceRelabel q (firstTreeBalancedRoleEnum rq hbal)
  let A' := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum ra H.1.property)
  obtain ⟨b,w,hb,hw⟩ := vacuumPlanar_roleSlots_equiv_of_role E hroles hbal H.1.property
  have hBlack : Q'.blackVertex = A'.blackVertex ∘ b := by
    funext j
    have h := (hE (firstTreeRoleBlackSlot rq hbal j)).1
    rw [hb j] at h
    exact h.symm
  have hWhite : Q'.whiteVertex = A'.whiteVertex ∘ w := by
    funext j
    have h := (hE (firstTreeRoleWhiteSlot rq hbal j)).1
    rw [hw j] at h
    exact h.symm
  let S := H.2.1
  obtain ⟨e,he⟩ := physicalT3_nativeUVHistoryEquiv_BBF S.val b w
    A'.blackVertex A'.whiteVertex 0 0 0 (fun _ : Fin 0 => 1) (by simp)
  let g := e.symm H.2.2.1.val
  have hCompat : ContractionHistoryCompatible S.val.toList Q'.blackVertex Q'.whiteVertex g := by
    rw [hBlack, hWhite, (he g).2.2.1, e.apply_symm_apply H.2.2.1.val]
    exact (Finset.mem_filter.mp H.2.2.1.property).2
  let ep := vacuum_fixedChoiceEquiv q cq choice rfl
  exact ⟨ep ⟨S, ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCompat⟩⟩⟩⟩

end TiltedIsing.Impl.RG.Packet3
