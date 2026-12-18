-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberBudget
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # From physical reference patches to quotient budgets

See the proof of Proposition 3.23 [`prop:interface-first-fiber`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. This module supplies the geometric
patch reduction for the actual first-fiber sum. It does not assume or
assert the missing unconditional quotient activity estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Projection from physical cube orbits to physical-column orbits. The
height offsets disappear under this projection (§3.3.2 [`sec:interface-first-fiber`]). -/
def physicalQuotientColumn (Q : FiniteTransverseQuotient) :
    PhysicalQuotientCarrier Q →+ TransverseQuotientSites Q :=
  QuotientAddGroup.lift (quotientPhysicalPeriods Q)
    { toFun := fun c => QuotientAddGroup.mk (squareOfCube c)
      map_zero' := by rfl
      map_add' := by
        intro a b
        change (QuotientAddGroup.mk (squareOfCube a + squareOfCube b) :
          TransverseQuotientSites Q) = _
        exact map_add (QuotientAddGroup.mk' Q.periods) _ _ }
    (by
      rintro c ⟨p, rfl⟩
      change (QuotientAddGroup.mk (p.val) : TransverseQuotientSites Q) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr p.property)

@[simp] theorem physicalQuotientColumn_mk (Q : FiniteTransverseQuotient) (c : Cube) :
    physicalQuotientColumn Q (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (squareOfCube c) := rfl

/-- The base column of an oriented face orbit. Directions and occupied-side
labels are still retained in the face carrier (§3.3.2 [`sec:interface-first-fiber`]). -/
def quotientFaceColumn (Q : FiniteTransverseQuotient)
    (q : QuotientOrientedFace Q) : TransverseQuotientSites Q :=
  physicalQuotientColumn Q q.1.1

/-- The finite column patch read from `W`. Each reference face contributes
at most one column, independently of the reference heights. -/
def interfaceFirstBudgetColumnPatch (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    Finset (TransverseQuotientSites Q) :=
  W.image (fun q => quotientFaceColumn Q q.val)

theorem interfaceFirstBudgetColumnPatch_card_le (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    (interfaceFirstBudgetColumnPatch Q S W).card ≤ W.card :=
  Finset.card_image_le

/-- Every supported column supplies its actual horizontal reference dot to
the full third-stage footprint (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). This includes wrapped and
whole-torus supports and makes no connectedness assumption. -/
theorem thirdStageQuotientFootprint_column (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (v : TransverseQuotientSites Q) (hv : v ∈ D) :
    ∃ q ∈ thirdStageQuotientFootprint Q S D, quotientFaceColumn Q q = v := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  let c : Cube := (x.1, x.2, S.val x - 1)
  let q : OrientedReferenceFace := ((c, 2), true)
  have hdot : q ∈ orientedReferenceFaces (sosSpin S.val) := by
    constructor
    · simp [q, c, IsReferencePlaquette, sosSpin, TiltedIsing.unitVec]
    · simp [q, c, sosSpin]
  have hx : x ∈ nbhd2 (quotientSupportLift Q D) :=
    mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])
  refine ⟨quotientOrientedFace Q q, ?_, rfl⟩
  exact ⟨q, ⟨hdot, hx⟩, rfl⟩

/-- Full-footprint inclusion forces support inclusion in the column patch,
with no loss depending on `S` (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem interfaceFirstBudgetSupports_subset_columnPatch (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S))
    (D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ interfaceFirstBudgetSupports Q S W) :
    D ⊆ interfaceFirstBudgetColumnPatch Q S W := by
  have hfoot := (Finset.mem_filter.mp hD).2
  intro v hv
  obtain ⟨q, hq, hqv⟩ := thirdStageQuotientFootprint_column Q S (D : Set _) v hv
  obtain ⟨r, hr, hrq⟩ := hfoot hq
  apply Finset.mem_image.mpr
  exact ⟨r, hr, (congrArg (quotientFaceColumn Q) hrq).trans hqv⟩

/-- Every footprint-restricted support belongs to the ordinary quotient
budget on the extracted column patch. -/
theorem interfaceFirstBudgetSupports_subset_quotientBudgetSupports
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S)) :
    interfaceFirstBudgetSupports Q S W ⊆
      quotientBudgetSupports Q (interfaceFirstBudgetColumnPatch Q S W) := by
  intro D hD
  have hbase := (Finset.mem_filter.mp hD).1
  have h := (mem_quotientBudgetSupports Q _ D).mp hbase
  exact (mem_quotientBudgetSupports Q _ D).mpr
    ⟨interfaceFirstBudgetSupports_subset_columnPatch Q S W D hD, h.2⟩

/-- Geometric reduction of the actual first-fiber budget to the actual
quotient budget. Both sides use the same excess-weighted activities; no
cardinality-only model replaces them (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem interfaceFirstBudgetSum_le_quotientActualBudgetSum (t : ℝ)
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S)) :
    interfaceFirstBudgetSum t Q S W ≤
      quotientActualBudgetSum t Q S (interfaceFirstBudgetColumnPatch Q S W) := by
  unfold interfaceFirstBudgetSum quotientActualBudgetSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro F hF
    obtain ⟨hF, hcompat⟩ := Finset.mem_filter.mp hF
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hcompat⟩
    exact (Finset.mem_powerset.mp hF).trans
      (interfaceFirstBudgetSupports_subset_quotientBudgetSupports Q S W)
  · intro F _ _
    exact bot_le

end
end TiltedIsing.Impl.Interface
