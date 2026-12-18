-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.QuotientFacePaths
public import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Connected physical graph footprints on the torus

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]. Lift a support-restricted quotient
path, join its dots by complete physical walls, and identify only the
last dot by the prescribed period. All intermediate faces remain in the
actual footprint. This covers noncontractible and full-torus supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Every pair of footprint faces has a path in the footprint on the
physical quotient, without requiring the full periodic lift to be connected. -/
theorem axisReferenceFootprint_orbitPaths {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (σ : PeriodicTorusSurface n Θ₁ Θ₂) (h : Square → ℤ)
    (hg : AxisHeightGraph i σ.1 h) (D : Set (AxisSquareTorus n Θ₁ Θ₂ i))
    (hD : AxisQuotientSqStarConnected i D)
    (q r : OrientedReferenceFace)
    (hq : q ∈ axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D)))
    (hr : r ∈ axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D))) :
    FaceOrbitReach (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D))) q r := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let N := nbhd2 (axisSupportLift i D)
  let x := axisPlanePoint i q.1.1
  let y := axisPlanePoint i r.1.1
  obtain ⟨a,ha,hxa⟩ := mem_nbhd2_exists hq.2.1
  obtain ⟨b,hb,hyb⟩ := mem_nbhd2_exists hr.2.1
  have haN : a ∈ N := mem_nbhd2_of_sqStarDist_le ha (by simp [sqStarDist_eq_supDist])
  have hbN : b ∈ N := mem_nbhd2_of_sqStarDist_le hb (by simp [sqStarDist_eq_supDist])
  have hab := hD (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) ha hb
  obtain ⟨c,hc,hac⟩ := axisSupport_path_lift hab a rfl ha
  have hcD : c ∈ axisSupportLift i D := by
    change (QuotientAddGroup.mk c : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
    rw [hc]
    exact hb
  have hcN : c ∈ N := mem_nbhd2_of_sqStarDist_le hcD (by simp [sqStarDist_eq_supDist])
  have hqx := (axisReferenceFootprint_faceToDot i σ.1 h hg N q hq).orbits Q
  have hry := (axisReferenceFootprint_faceToDot i σ.1 h hg N r hr).orbits Q
  have hxa' := (axisReferenceFootprint_dotPath i σ.1 h hg N hq.2.1
    (nbhd2_path_to_center ha hxa)).orbits Q
  have hyb' := (axisReferenceFootprint_dotPath i σ.1 h hg N hr.2.1
    (nbhd2_path_to_center hb hyb)).orbits Q
  have hac' := (axisReferenceFootprint_dotPath i σ.1 h hg N haN
    (nbhd2_path_of_starPath hac)).orbits Q
  have hcb : FaceOrbitReach Q (axisReferenceFootprint i σ.1 N)
      (axisColumnDot i c (h c)) (axisColumnDot i b (h b)) :=
    FaceOrbitReach.of_orbit_eq Q (axisColumnDot_mem i σ.1 h hg N c hcN)
      (axisColumnDot_orbit_eq i σ h hg c b hc)
  exact hqx.trans (hxa'.trans (hac'.trans (hcb.trans (hyb'.symm.trans hry.symm))))

/-- Complete physical dot-and-wall footprints of connected quotient supports
are connected in their induced physical face graph, §3.2.1 [`sec:sos-histories`]. -/
theorem axisReferenceFootprint_quotientConnected {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (σ : PeriodicTorusSurface n Θ₁ Θ₂) (hσ : AntitoneIn i σ.1)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (hne : D.Nonempty)
    (hD : AxisQuotientSqStarConnected i D) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D)))).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let P := axisReferenceFootprint i σ.1 (nbhd2 (axisSupportLift i D))
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ σ.property.choose
    σ.1 σ.property.choose_spec i
  have hg := axisHeightGraph_of_antitone i σ.1 hσ hends
  obtain ⟨q,hq⟩ := axisReferenceFootprint_nonempty i σ.1 hσ hends
    (axisSupportLift i D) (axisSupportLift_nonempty i D hne)
  haveI : Nonempty ↥(quotientOrientedFace Q '' P) := ⟨⟨_,q,hq,rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨u,q,hq,rfl⟩ ⟨v,r,hr,rfl⟩
  obtain ⟨_,_,hp⟩ := axisReferenceFootprint_orbitPaths i σ _ hg D hD q r hq hr
  exact hp

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Outer assigned reference footprints are connected, with paths inside
the actual footprint on the periodic quotient (§3.2.1 [`sec:sos-histories`]). -/
theorem historyOuterFootprint_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect H) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyOuterFootprint H a)).Connected :=
  axisReferenceFootprint_quotientConnected 0 φ hφ.1 a.val.support
    (H.outerSupportsNonempty a.val a.property) a.val.connected

/-- Inner footprints before carrying are connected as physical graph-surface
footprints, even when their diagonal projection folds (§3.2.1 [`sec:sos-histories`]). -/
theorem historyInnerFootprint_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect H) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyInnerFootprint H g)).Connected :=
  axisReferenceFootprint_quotientConnected 1
    ⟨H.intermediate,H.intermediatePeriodic⟩ (historyIntermediate_antitone_inner H)
    g.val.support (H.innerSupportsNonempty g.val g.property) g.val.connected

/-- Third-stage assigned footprints are read on the original monotone
reference and are connected on its physical quotient (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceThirdAssignedFootprint_quotientConnected
    (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 H.finalSurface) (hne : d.support.Nonempty) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)))).Connected :=
  axisReferenceFootprint_quotientConnected 2 φ hφ.2.2 d.support hne d.connected

end TiltedIsing.Impl.Interface
