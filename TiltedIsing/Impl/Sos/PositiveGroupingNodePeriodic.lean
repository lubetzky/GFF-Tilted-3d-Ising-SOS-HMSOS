-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeComponents

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Membership in a lifted support neighbourhood depends only on the transverse orbit. -/
theorem sosGrouping_neighborhood_mem_of_quotient_eq (L : AddSubgroup Square)
    (D : Set (Square ⧸ L)) (x y : Square)
    (he : (QuotientAddGroup.mk x : Square ⧸ L) = QuotientAddGroup.mk y) :
    x ∈ nbhd2 ((QuotientAddGroup.mk : Square → Square ⧸ L) ⁻¹' D) ↔
      y ∈ nbhd2 ((QuotientAddGroup.mk : Square → Square ⧸ L) ⁻¹' D) := by
  suffices hf : ∀ x y : Square,
      (QuotientAddGroup.mk x : Square ⧸ L) = QuotientAddGroup.mk y →
      x ∈ nbhd2 ((QuotientAddGroup.mk : Square → Square ⧸ L) ⁻¹' D) →
      y ∈ nbhd2 ((QuotientAddGroup.mk : Square → Square ⧸ L) ⁻¹' D) from
    ⟨hf x y he, hf y x he.symm⟩
  intro x y he hx
  obtain ⟨z, hz, hdist⟩ := mem_nbhd2_exists hx
  let z' := z - (x - y)
  have hzq : (QuotientAddGroup.mk z' : Square ⧸ L) = QuotientAddGroup.mk z := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hp := L.neg_mem (QuotientAddGroup.eq_iff_sub_mem.mp he)
    convert hp using 1 <;> dsimp [z'] <;> abel
  have hz' : z' ∈ (QuotientAddGroup.mk : Square → Square ⧸ L) ⁻¹' D := by
    change (QuotientAddGroup.mk z' : Square ⧸ L) ∈ D
    rw [hzq]
    exact hz
  apply mem_nbhd2_of_sqStarDist_le hz'
  have hd : sqStarDist y z' = sqStarDist x z := by
    simp only [sqStarDist_eq_supDist, z', Prod.fst_sub, Prod.snd_sub]
    congr 2 <;> omega
  exact hd ▸ hdist

/-- Projecting a physical period to either sorting plane preserves its prescribed quotient. -/
theorem sosGrouping_projection_eq_of_period (i : Fin 3) (c d : Cube)
    (hp : c - d ∈ physicalLattice n Θ₁ Θ₂) :
    (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i d) := by
  obtain ⟨p, hp⟩ := hp
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨p, ?_⟩
  change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p) = _
  rw [hp]
  exact (axisProjection i).map_sub c d

/-- Complete dot-and-wall footprints are saturated under physical face-orbit equivalence. -/
theorem sosGrouping_axisFootprint_mem_of_orbit_eq (i : Fin 3)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) (D : Set (AxisSquareTorus n Θ₁ Θ₂ i))
    (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D)) ↔
      r ∈ axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D)) := by
  have hc := congrArg (fun q => q.1.1) he
  have hj : q.1.2 = r.1.2 := congrArg (fun q => q.1.2) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hp' : q.1.1 + TiltedIsing.unitVec q.1.2 -
      (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ physicalLattice n Θ₁ Θ₂ := by
    simpa only [hj, add_sub_add_right_eq_sub] using hp
  have h₀ := sosGrouping_neighborhood_mem_of_quotient_eq _ D _ _
    (sosGrouping_projection_eq_of_period i _ _ hp)
  have h₁ := sosGrouping_neighborhood_mem_of_quotient_eq _ D _ _
    (sosGrouping_projection_eq_of_period i _ _ hp')
  have hf := orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ (Classical.choose σ.2)
    σ.1 (Classical.choose_spec σ.2) q r he
  exact and_congr hf (and_congr h₀ h₁)

/-- Carried inner footprints retain their meaning on the physical quotient, including new
faces whose entire creating outer footprint is their carrier. -/
theorem sosGrouping_carriedFootprint_mem_of_orbit_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (g : HistoryInnerDefect h)
    (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ historyCarriedFootprint h g ↔ r ∈ historyCarriedFootprint h g := by
  suffices hf : ∀ q r : OrientedReferenceFace,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r →
      q ∈ historyCarriedFootprint h g → r ∈ historyCarriedFootprint h g from
    ⟨hf q r he, hf r q he.symm⟩
  intro q r he hq
  obtain ⟨s, hs, hcarrier⟩ := Set.mem_iUnion₂.mp hq
  rcases hcarrier with hcommon | ⟨a, ha, hqa⟩
  · rcases hcommon with ⟨rfl, hH, hφq⟩
    have hr := (sosGrouping_axisFootprint_mem_of_orbit_eq 1
      ⟨h.intermediate, h.intermediatePeriodic⟩ g.1.support q r he).mp hs
    have hrφ := (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂
      (Classical.choose φ.2) φ.1 (Classical.choose_spec φ.2) q r he).mp hφq
    exact Set.mem_iUnion₂.mpr ⟨r, hr, Or.inl ⟨rfl, hr.1, hrφ⟩⟩
  · have hra := (sosGrouping_axisFootprint_mem_of_orbit_eq 0 φ a.1.support q r he).mp hqa
    exact Set.mem_iUnion₂.mpr ⟨s, hs, Or.inr ⟨a, ha, hra⟩⟩

/-- Every assigned footprint, and hence every component footprint, is a set of face orbits. -/
theorem sosGrouping_assignedFootprint_mem_of_orbit_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (d : HistoryDefect h)
    (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ historyAssignedFootprint h d ↔ r ∈ historyAssignedFootprint h d := by
  cases d with
  | inl a => exact sosGrouping_axisFootprint_mem_of_orbit_eq 0 φ a.1.support q r he
  | inr g => exact sosGrouping_carriedFootprint_mem_of_orbit_eq h g q r he

/-- Distinct source components have disjoint footprints on the finite quotient as well as
on the common physical lift. Wrapping does not merge components (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_componentFootprint_disjoint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (historyOverlapGraph h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (sosGrouping_componentFootprint h C) (sosGrouping_componentFootprint h D) := by
  apply Set.disjoint_left.mpr
  intro q hqC hqD
  obtain ⟨a, ha, x, ⟨r, hr, hxr⟩, hxq⟩ := Set.mem_iUnion₂.mp hqC
  obtain ⟨b, hb, y, ⟨s, hs, hys⟩, hyq⟩ := Set.mem_iUnion₂.mp hqD
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  have hxy : x = y := e.symm.injective (hxq.trans hyq.symm)
  have hrs : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) s :=
    hxr.symm.trans ((congrArg Subtype.val hxy).trans hys)
  have hrb := (sosGrouping_assignedFootprint_mem_of_orbit_eq h b r s hrs).mpr hs
  exact Set.disjoint_left.mp (historyFootprint_disjoint h C D hne)
    (Set.mem_iUnion₂.mpr ⟨a, ha, hr⟩) (Set.mem_iUnion₂.mpr ⟨b, hb, hrb⟩)

/-- Each quotient component footprint is nonempty, so the disjoint-footprint collection has
no duplicate pattern labels. -/
theorem sosGrouping_componentFootprint_nonempty
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosGrouping_componentFootprint h C).Nonempty := by
  obtain ⟨d, hd⟩ := C.exists_rep
  obtain ⟨r, hr⟩ := historyAssignedFootprint_nonempty h d
  let x : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r,
      r, historyAssignedFootprint_subset h d hr, rfl⟩
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  refine ⟨e.symm x, Set.mem_iUnion₂.mpr ⟨d, ?_, x, ⟨r, hr, rfl⟩, rfl⟩⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mpr hd

theorem sosGrouping_componentFootprint_injective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Function.Injective (sosGrouping_componentFootprint h) := by
  intro C D he
  by_contra hne
  obtain ⟨q, hq⟩ := sosGrouping_componentFootprint_nonempty h C
  exact Set.disjoint_left.mp (sosGrouping_componentFootprint_disjoint h C D hne)
    hq (he ▸ hq)

end TiltedIsing.Impl.Sos

end
