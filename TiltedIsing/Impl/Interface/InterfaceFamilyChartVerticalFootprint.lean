-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBoxGeometry
public import TiltedIsing.Impl.Interface.InterfaceFamilyVerticalSlotLift

/-! # Old third-stage footprint orbits of a copied vertical defect

A valid slot lifts to the radius-two neighborhood in the actual chart.
Moving a reference face to that slot fixes its other endpoint because
the chart also embeds the adjacent slots (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The entire actual vertical footprint projects from the planar footprint
on the unsaturated support. This applies to both dots and walls. -/
theorem verticalFootprint_orbits_of_embedded_support
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    {σ : Cube → Bool} (d : AxisTorusDefect n a b 2 σ) (hd : d.support.Nonempty)
    (D V : Set Square)
    (hD : d.support = (QuotientAddGroup.mk : Square → VSlot n a b) '' D)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → VSlot n a b) V)
    (hbuf : ∀ x ∈ nbhd2 D, x ∈ V ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ V) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
      axisReferenceFootprint 2 φ.1 (nbhd2 D) := by
  have hslot (x : Square) : x ∈ nbhd2 (axisSupportLift 2 d.support) ↔
      (QuotientAddGroup.mk x : VSlot n a b) ∈
        (QuotientAddGroup.mk : Square → VSlot n a b) '' nbhd2 D := by
    rw [nbhd2_axisSupportLift_eq_slotRegion d hd, ← verticalSlots_eq_image_of_support d hd D hD]
    rfl
  have hend (q : OrientedReferenceFace) (hqx : axisPlanePoint 2 q.1.1 ∈ nbhd2 D) :
      axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ V := by
    rcases q with ⟨⟨c, j⟩, s⟩
    fin_cases j
    · simpa [axisPlanePoint, verticalNeighbor, TiltedIsing.unitVec, Prod.add_def] using
        (hbuf _ hqx).2 0
    · simpa [axisPlanePoint, verticalNeighbor, TiltedIsing.unitVec, Prod.add_def] using
        (hbuf _ hqx).2 1
    · simpa [axisPlanePoint, TiltedIsing.unitVec, Prod.add_def] using (hbuf _ hqx).1
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, he⟩ := (hslot _).mp hq.2.1
    have hperiod : x - axisPlanePoint 2 q.1.1 ∈ (axisPeriodMap n a b 2).range :=
      QuotientAddGroup.eq_iff_sub_mem.mp he
    obtain ⟨δ, hδ, hplane⟩ := exists_physicalPeriod_of_mem_range hperiod
    let q' : OrientedReferenceFace := ((q.1.1 + δ, q.1.2), q.2)
    have hq' := mem_orientedReferenceFaces_translate hφ hq.1 hδ
    have hq'x : axisPlanePoint 2 q'.1.1 = x := by
      change axisPlanePoint 2 (q.1.1 + δ) = _
      have hs := (axisProjection 2).map_add q.1.1 δ
      change axisPlanePoint 2 (q.1.1 + δ) = axisPlanePoint 2 q.1.1 + (δ.1, δ.2.1) at hs
      rw [hs, hplane]
      abel
    have hx' : axisPlanePoint 2 q'.1.1 ∈ nbhd2 D := hq'x.symm ▸ hx
    have hv := hend q' hx'
    let u := axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2)
    let v := axisPlanePoint 2 (q'.1.1 + TiltedIsing.unitVec q'.1.2)
    obtain ⟨y, hy, hyq⟩ := (hslot u).mp hq.2.2
    have hqu : (QuotientAddGroup.mk v : VSlot n a b) = QuotientAddGroup.mk u := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hs : v - u = (δ.1, δ.2.1) := by
        change axisPlanePoint 2 (q.1.1 + δ + TiltedIsing.unitVec q.1.2) -
          axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2) = _
        change axisProjection 2 (_ + _ + _) - axisProjection 2 (_ + _) = axisProjection 2 δ
        simp only [map_add]
        abel
      rw [hs]
      exact physicalLattice_horizontal_mem_range hδ
    have heq : y = v := hinj (hbuf y hy).1 hv (hyq.trans hqu.symm)
    refine ⟨q', ⟨hq', hx', ?_⟩, orbit_eq_of_faceTile_eq hφ hq' hq.1 (faceTile_translate hφ hq.1 hδ)⟩
    change v ∈ nbhd2 D
    rwa [← heq]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, ⟨hq.1, ?_, ?_⟩, rfl⟩
    · exact (hslot _).mpr ⟨_, hq.2.1, rfl⟩
    · exact (hslot _).mpr ⟨_, hq.2.2, rfl⟩

end
end TiltedIsing.Impl.Interface
