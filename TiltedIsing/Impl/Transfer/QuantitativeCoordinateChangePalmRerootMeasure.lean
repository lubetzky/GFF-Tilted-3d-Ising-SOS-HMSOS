-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmConditioning
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeErgodicAction

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

/-!
# Reroot invariance of the physical Palm restriction

The normalized restriction to the rooted proper-lift section is invariant under physical rerooting.
The proof partitions according to the unique diagonal anchor of the target horizontal face, uses
stationarity for each fixed diagonal translation, and reassembles the partition using the inverse
reroot action. This supplies the Palm invariance used by the reference-height mean-profile bridge.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

/-- The rooted matching space for the canonical horizontal-face Palm section. -/
abbrev CoordinateChangePalmMatching :=
  {M : Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection}

/-- The unnormalized Palm restriction, represented on the rooted matching subtype. -/
noncomputable def coordinateChangePalmSubtypeMeasure
    (L : StationaryErgodicLozengeLaw) : Measure CoordinateChangePalmMatching :=
  L.measure.comap Subtype.val

private theorem coordinateChangePalmReroot_eq_shift
    (M : Dimers.PlaneHoneycombMatching) (hM : M ∈ physicalPalmSection)
    (v a : HexCoord)
    (ha : physicalHorizontalAnchor M (v + (1, 1)) = a) :
    physicalRerootMatching M v = liftShift a M := by
  rw [physicalRerootMatching, physicalHorizontalAnchor_root M hM.1 hM.2, ha]
  simp [liftShift]

/-- The Palm reroot equivalence preserves the (unnormalized) Palm restriction. -/
theorem coordinateChangePalmReroot_measurePreserving
    (L : StationaryErgodicLozengeLaw) (v : HexCoord) :
    MeasurePreserving (physicalPalmRerootAction v)
      (coordinateChangePalmSubtypeMeasure L) (coordinateChangePalmSubtypeMeasure L) := by
  classical
  let P := CoordinateChangePalmMatching
  let ν := coordinateChangePalmSubtypeMeasure L
  let BmeasEmbedding := MeasurableEmbedding.subtype_coe physicalPalmSection_measurable
  refine ⟨(physicalPalmRerootAction v).measurable_toFun, ?_⟩
  apply Measure.ext
  intro E hE
  have hEpre : MeasurableSet (physicalPalmRerootAction v ⁻¹' E) :=
    (physicalPalmRerootAction v).measurable_toFun hE
  let B : Set Dimers.PlaneHoneycombMatching := (↑) '' E
  have hB : MeasurableSet B := BmeasEmbedding.measurableSet_image' hE
  let Qsub : HexCoord → Set P := fun a =>
    {x | physicalHorizontalAnchor x.val (v + (1, 1)) = a ∧ liftShift a x.val ∈ B}
  let Q : HexCoord → Set Dimers.PlaneHoneycombMatching := fun a => (↑) '' Qsub a
  let R : HexCoord → Set Dimers.PlaneHoneycombMatching := fun a => liftShift a '' Q a
  let A : Set Dimers.PlaneHoneycombMatching :=
    {M | M ∈ physicalPalmSection ∧ physicalRerootMatching M v ∈ B}
  have hanchor : Measurable (fun x : P =>
      physicalHorizontalAnchor x.val (v + (1, 1))) :=
    measurable_physicalHorizontalAnchor_on_graph_section physicalPalmSection
      (fun M hM => hM.1) (v + (1, 1))
  have hshift (a : HexCoord) : Measurable (liftShift a) :=
    (coordinateChangeLiftShiftEquiv a).measurable_toFun
  have hQsub (a : HexCoord) : MeasurableSet (Qsub a) := by
    exact (hanchor (measurableSet_singleton a)).inter
      (((hshift a).comp measurable_subtype_coe) hB)
  have hQmeas (a : HexCoord) : MeasurableSet (Q a) :=
    BmeasEmbedding.measurableSet_image' (hQsub a)
  have hRmeas (a : HexCoord) : MeasurableSet (R a) :=
    (coordinateChangeLiftShiftEquiv a).measurableEmbedding.measurableSet_image'
      (hQmeas a)
  have hQunion : (⋃ a, Q a) = A := by
    ext M
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Q, Qsub, Set.mem_image]
    constructor
    · rintro ⟨a, x, ⟨hanchorx, hshiftx⟩, rfl⟩
      refine ⟨x.property, ?_⟩
      rw [coordinateChangePalmReroot_eq_shift x.val x.property v a hanchorx]
      exact hshiftx
    · rintro ⟨hM, hrooted⟩
      let x : P := ⟨M, hM⟩
      refine ⟨physicalHorizontalAnchor M (v + (1, 1)), x, ?_, rfl⟩
      change physicalHorizontalAnchor M (v + (1, 1)) =
        physicalHorizontalAnchor M (v + (1, 1)) ∧ _
      constructor
      · rfl
      · change liftShift (physicalHorizontalAnchor M (v + (1, 1))) M ∈ B
        rw [coordinateChangePalmReroot_eq_shift M hM v
          (physicalHorizontalAnchor M (v + (1, 1))) rfl] at hrooted
        exact hrooted
  have hQdisj : Pairwise fun a b => Disjoint (Q a) (Q b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro M hMa hMb
    rcases hMa with ⟨x, hx, hxm⟩
    rcases hMb with ⟨y, hy, hym⟩
    have hxy : x = y := Subtype.ext (hxm.trans hym.symm)
    subst y
    exact hab (hx.1.symm.trans hy.1)
  have hRdisj : Pairwise fun a b => Disjoint (R a) (R b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro N hNa hNb
    rcases hNa with ⟨M, hMa, hMN⟩
    rcases hNb with ⟨M', hMb, hM'N⟩
    rcases hMa with ⟨x, hx, rfl⟩
    rcases hMb with ⟨y, hy, rfl⟩
    have hphysical : physicalRerootMatching x.val v = physicalRerootMatching y.val v := by
      calc
        physicalRerootMatching x.val v = liftShift a x.val :=
          coordinateChangePalmReroot_eq_shift x.val x.property v a hx.1
        _ = liftShift b y.val := hMN.trans hM'N.symm
        _ = physicalRerootMatching y.val v :=
          (coordinateChangePalmReroot_eq_shift y.val y.property v b hy.1).symm
    have hxact : physicalPalmRerootAction v x = physicalPalmRerootAction v y := by
      apply Subtype.ext
      exact hphysical
    have hxy := (physicalPalmRerootAction v).injective hxact
    exact hab (hx.1.symm.trans (by simpa [hxy] using hy.1))
  have hRunion : (⋃ a, R a) = B := by
    ext N
    simp only [Set.mem_iUnion, R, Set.mem_image]
    constructor
    · rintro ⟨a, M, hM, rfl⟩
      rcases hM with ⟨x, hx, rfl⟩
      exact hx.2
    · intro hN
      rcases hN with ⟨y, hy, rfl⟩
      let M := (physicalPalmRerootAction (-v) y).val
      have hM : M ∈ physicalPalmSection := (physicalPalmRerootAction (-v) y).property
      have hMroot : physicalRerootMatching M v = y.val := by
        have hgroup := physicalPalmRerootAction_add v (-v)
        have hzero : v + -v = (0, 0) := by ext <;> simp
        rw [hzero] at hgroup
        have hact := congrArg (fun e : MeasurableEquiv P P => (e y)) hgroup
        rw [physicalPalmRerootAction_zero] at hact
        have hval := congrArg Subtype.val hact.symm
        change physicalRerootMatching M v = y.val at hval
        simpa [M, physicalPalmRerootAction_apply_val] using hval
      let a := physicalHorizontalAnchor M (v + (1, 1))
      have hshiftM : liftShift a M = y.val := by
        rw [← hMroot]
        exact (coordinateChangePalmReroot_eq_shift M hM v a rfl).symm
      refine ⟨a, M, ?_, hshiftM⟩
      refine ⟨⟨M, hM⟩, ?_, rfl⟩
      change physicalHorizontalAnchor M (v + (1, 1)) = a ∧ liftShift a M ∈ B
      constructor
      · rfl
      · rw [hshiftM]
        exact ⟨y, hy, rfl⟩
  have hQimage (a : HexCoord) :
      L.measure (Q a) = L.measure (R a) := by
    have hpre : liftShift a ⁻¹' R a = Q a := by
      ext M
      constructor
      · rintro ⟨M', hM', hEq⟩
        have hMM' : M = M' := (coordinateChangeLiftShiftEquiv a).injective hEq.symm
        simpa [hMM'] using hM'
      · intro hM
        exact ⟨M, hM, rfl⟩
    calc
      L.measure (Q a) = L.measure (liftShift a ⁻¹' R a) := by rw [hpre]
      _ = L.measure (R a) :=
        (coordinateChangeLiftShift_measurePreserving L a).measure_preimage
          (hRmeas a).nullMeasurableSet
  have hAimage : (Subtype.val) '' (physicalPalmRerootAction v ⁻¹' E) = A := by
    ext M
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, ?_⟩
      change physicalPalmRerootAction v x ∈ E at hx
      exact ⟨physicalPalmRerootAction v x, hx,
        (physicalPalmRerootAction_apply_val v x).symm⟩
    · rintro ⟨hM, hreroot⟩
      rcases hreroot with ⟨y, hy, hval⟩
      refine ⟨⟨M, hM⟩, ?_, rfl⟩
      have hxy : physicalPalmRerootAction v ⟨M, hM⟩ = y := by
        apply Subtype.ext
        exact (physicalPalmRerootAction_apply_val v ⟨M, hM⟩).trans hval.symm
      simpa [hxy] using hy
  have hleft : ν (physicalPalmRerootAction v ⁻¹' E) = L.measure A := by
    calc
      ν (physicalPalmRerootAction v ⁻¹' E) =
          L.measure ((Subtype.val) '' (physicalPalmRerootAction v ⁻¹' E)) := by
            simpa [ν, coordinateChangePalmSubtypeMeasure] using
              (comap_subtype_coe_apply physicalPalmSection_measurable L.measure
                (physicalPalmRerootAction v ⁻¹' E))
      _ = L.measure A := by rw [hAimage]
  have hright : ν E = L.measure B := by
    calc
      ν E = L.measure ((Subtype.val) '' E) := by
        simpa [ν, coordinateChangePalmSubtypeMeasure] using
          (comap_subtype_coe_apply physicalPalmSection_measurable L.measure E)
      _ = L.measure B := rfl
  calc
    (Measure.map (physicalPalmRerootAction v) ν) E =
        ν (physicalPalmRerootAction v ⁻¹' E) := by
          exact (physicalPalmRerootAction v).map_apply E
    _ = L.measure A := hleft
    _ = ∑' a, L.measure (Q a) := by
          rw [← hQunion, measure_iUnion hQdisj hQmeas]
    _ = ∑' a, L.measure (R a) := tsum_congr hQimage
    _ = L.measure B := by
          rw [← hRunion, measure_iUnion hRdisj hRmeas]
    _ = ν E := hright.symm

/-! ### Statement — Palm reroot invariance

`coordinateChangePalmReroot_measurePreserving` states that the physical reroot equivalence on the
rooted proper-lift section preserves the unnormalized Palm restriction, represented as
`L.measure.comap Subtype.val`.

- Stationary diagonal law: `L`.
- Physical displacement: `v`.
- Rooted Palm carrier and map: `CoordinateChangePalmMatching` and
  `physicalPalmRerootAction v`.
- Conclusion: `MeasurePreserving` for the Palm restriction.
- Proof: partition the source by the unique anchor of the target horizontal face, apply
  stationarity to each fixed diagonal translation, and use the inverse physical reroot action to
  show that the translated pieces partition the target Palm set.
- Source: §6.2.3 [`sec:hmsos-rooting`]; physical reroot geometry is
  `§6.1 [`sec:quantitative-coordinate-change`]`.
-/

end TiltedIsing.Impl.Transfer

end
