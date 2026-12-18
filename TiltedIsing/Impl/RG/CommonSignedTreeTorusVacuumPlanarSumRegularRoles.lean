-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRoleReindex
import Mathlib.Tactic

/-! # The balanced original choices for regular planar histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem vacuumPlanar_roleCount_eq_of_reindex
    {n m : ℕ} (r : Fin n → FirstTreeFieldRole) (s : Fin m → FirstTreeFieldRole)
    (E : Fin n ≃ Fin m) (h : ∀ j, s (E j) = r j) (c : FirstTreeFieldRole) :
    firstTreeRoleCount r c = firstTreeRoleCount s c := by
  let e : {j // r j = c} ≃ {j // s j = c} :=
    { toFun := fun j => ⟨E j.val, (h j.val).trans j.property⟩
      invFun := fun j => ⟨E.symm j.val, (h (E.symm j.val)).symm.trans
        (by rw [E.apply_symm_apply]; exact j.property)⟩
      left_inv := fun j => Subtype.ext (E.symm_apply_apply _)
      right_inv := fun j => Subtype.ext (E.apply_symm_apply _) }
  exact Fintype.card_congr e

private theorem vacuumPlanar_neg_colourIndex (c : Fin 2) :
    (!(decide (c = 0))) = (c != 0) := by
  fin_cases c <;> rfl

/-- An original quotient history yields a balanced full planar choice and
equivalent black and white blocks. The coordinate formula preserves the
actual site and owner used by each block. -/
theorem vacuumPlanar_regularProjection_colourBlocks
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v))
    (h : VacuumTorusTupleHistory q) :
    let A := vacuumBarePlanarWords P
    let Q := physicalTorusOuterWords q
    let a := firstTreeInputWordFamily A
    let qf := firstTreeInputWordFamily Q
    let la := firstTreeInputSlotLabel A
    let lq := firstTreeInputSlotLabel Q
    let cq j := ((lq j).2 != 0)
    let ca j := !(la j).2
    let rq := firstTreeChoiceRole cq h.1.val
    let bq := h.1.property
    ∃ choice : TorusFirstStepBBFChoice ca,
      choice.val = Finset.univ ∧
      let ra := firstTreeChoiceRole ca choice.val
      let ba := choice.property
      ∃ E : Fin (Fintype.card (FirstTreeInputSlot Q)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
        (∀ j, let x := la (E j)
          a.owner (E j) = qf.owner j ∧
          (x.1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (lq j).1 ∧
          x.2 = decide ((lq j).2 = 0) ∧ x ∈ (P (qf.owner j)).support) ∧
        ∃ B W : Fin (firstTreeRoleCount rq .fastBlack) ≃ Fin (firstTreeRoleCount ra .fastBlack),
          (∀ j, E (firstTreeRoleBlackSlot rq bq j) = firstTreeRoleBlackSlot ra ba (B j)) ∧
          (∀ j, E (firstTreeRoleWhiteSlot rq bq j) = firstTreeRoleWhiteSlot ra ba (W j)) := by
  classical
  intro A Q a qf la lq cq ca rq bq
  obtain ⟨E,hE⟩ := vacuumPlanar_regularProjection_originalPositions q P hi hp
  have hc (j : Fin (Fintype.card (FirstTreeInputSlot Q))) : ca (E j) = cq j := by
    change (!(la (E j)).2) = ((lq j).2 != 0)
    rw [(hE j).2.2.1, vacuumPlanar_neg_colourIndex]
  have hret := vacuumPlanar_bbfVacuumChoice_eq_univ h
  let ra := firstTreeChoiceRole ca Finset.univ
  have he (j : Fin (Fintype.card (FirstTreeInputSlot Q))) : ra (E j) = rq j := by
    change firstTreeChoiceRole ca Finset.univ (E j) = firstTreeChoiceRole cq h.1.val j
    rw [hret]
    simp only [firstTreeChoiceRole, Finset.mem_univ, ite_true, hc j]
  have hcard (c : FirstTreeFieldRole) : firstTreeRoleCount rq c = firstTreeRoleCount ra c :=
    vacuumPlanar_roleCount_eq_of_reindex rq ra E he c
  have ba : firstTreeRoleCount ra .fastWhite = firstTreeRoleCount ra .fastBlack :=
    (hcard _).symm.trans (bq.trans (hcard _))
  exact ⟨⟨Finset.univ,ba⟩,rfl,E,hE,vacuumPlanar_roleSlots_equiv_of_role E he bq ba⟩

end TiltedIsing.Impl.RG.Packet3

