-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPfaffian
import Mathlib.Tactic

/-! # The common translation in the mixed parent's absolute anchor sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private def mixedParentAnchorEquiv (r : ℕ) :
    ((Fin (r + 1) → Position) × Position) ≃ (Fin (r + 2) → Position) where
  toFun p := Fin.cases p.2 (fun i => p.1 i + p.2)
  invFun x := (fun i => x i.succ - x 0, x 0)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) rfl
    change p.1 i + p.2 - p.2 = p.1 i
    exact add_sub_cancel_right _ _
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact sub_add_cancel _ _

/-- Restore the common parent translation as a sum over the physical
anchor of the first child and the relative anchors of the other original
children. The phases and offsets inside each fixed translated point
assignment are the ones used before repinning the parent. -/
theorem printedPreparedFreshStarts_hasSum_of_relativePointRow_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentChargeComponent (charge u)
        (printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u)))
    let row (x : Fin (r + 2) → Position) := c * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    HasSum (fun p : (Fin (r + 1) → Position) × Position =>
      row (Fin.cases p.2 (fun i => p.1 i + p.2)))
      ((2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i)) := by
  intro field row
  let limit := (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
    row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i)
  have h : Summable (fun x => ‖row x‖) ∧ (∑' x, row x) = limit :=
    printedPreparedFreshStarts_tsum_of_translatedPointRow_of_packet_le D hj z hz A fresh hdegree
      majorana charge offset hlocal hbal hjl q c
  have hsum : HasSum row limit := by
    rw [← h.2]
    exact h.1.of_norm.hasSum
  change HasSum (row ∘ mixedParentAnchorEquiv r) limit
  exact ((mixedParentAnchorEquiv r).hasSum_iff).mpr hsum

/-- Restore the common parent translation as a sum over the physical
anchor of the first child and the relative anchors of the other original
children. The phases and offsets inside each fixed translated point
assignment are the ones used before repinning the parent. -/
theorem printedPreparedFreshStarts_hasSum_of_relativePointRow {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentChargeComponent (charge u)
        (printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u)))
    let row (x : Fin (r + 2) → Position) := c * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    HasSum (fun p : (Fin (r + 1) → Position) × Position =>
      row (Fin.cases p.2 (fun i => p.1 i + p.2)))
      ((2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i)) :=
  printedPreparedFreshStarts_hasSum_of_relativePointRow_of_packet_le D hj z hz A fresh hdegree
    majorana charge offset hlocal hbal (Nat.le_succ _) q c

end TiltedIsing.Impl.Reference.GMT17Printed
