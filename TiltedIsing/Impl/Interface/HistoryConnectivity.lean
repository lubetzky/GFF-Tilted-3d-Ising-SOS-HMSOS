-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintNonempty
public import TiltedIsing.Impl.PhaseTree.Geometry

/-! # Local geometry for carrying connected footprints

§3.2.1 [`sec:sos-histories`]: an edge between new and common faces attaches the common
face to the creating outer footprint. An edge between new faces cannot
switch creating defects. These statements concern physical plaquette
adjacency, including folds, and retain the occupied-side labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- Both endpoints of a bond, without forgetting the physical cube coordinates. -/
def BondEndpoint (b : Bond) (c : Cube) : Prop :=
  c = b.1 ∨ c = b.1 + TiltedIsing.unitVec b.2

/-- Two corners of an elementary square project within one square in every
sorting plane (§3.2.1 [`sec:sos-histories`]). -/
theorem squareVertex_axis_dist (c : Cube) (j k i : Fin 3) (hjk : j ≠ k) {x y : Cube}
    (hx : TiltedIsing.Impl.SquareVertex c j k x)
    (hy : TiltedIsing.Impl.SquareVertex c j k y) :
    sqStarDist (axisPlanePoint i x) (axisPlanePoint i y) ≤ 1 := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [sqStarDist_eq_supDist, axisPlanePoint, TiltedIsing.unitVec]

/-- Every incident column of one face is close to every incident column of
an edge-adjacent face. This uses physical adjacency before projection. -/
theorem plaquetteAdj_axis_dist (i : Fin 3) {b d : Bond}
    (hbd : TiltedIsing.PlaquetteAdj b d) {x y : Cube}
    (hx : BondEndpoint b x) (hy : BondEndpoint d y) :
    sqStarDist (axisPlanePoint i x) (axisPlanePoint i y) ≤ 1 := by
  obtain ⟨_, c, j, k, hjk, hb, hd⟩ := hbd
  have hxb := TiltedIsing.Impl.squareBond_endpoints c j k hb
  have hyd := TiltedIsing.Impl.squareBond_endpoints c j k hd
  apply squareVertex_axis_dist c j k i hjk
  · rcases hx with rfl | rfl
    · exact hxb.1
    · exact hxb.2
  · rcases hy with rfl | rfl
    · exact hyd.1
    · exact hyd.2

/-- A common reference face next to a newly created face belongs to the
creating defect's full reference footprint (§3.2.1 [`sec:sos-histories`]). -/
theorem axisDefect_adjacent_common_mem {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (q r : OrientedReferenceFace) (hq : q ∈ axisDefectAddedFaces d)
    (hr : r ∈ orientedReferenceFaces φ) (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    r ∈ axisReferenceFootprint i φ (nbhd2 (axisSupportLift i d.support)) := by
  obtain ⟨x, hx, hxd⟩ : ∃ x, BondEndpoint q.1 x ∧
      axisPlanePoint i x ∈ axisSupportLift i d.support := by
    rcases axisDefect_changedFace_incident d q (Or.inl hq) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  refine ⟨hr, ?_, ?_⟩
  · exact mem_nbhd2_of_sqStarDist_le hxd
      (by
        have hd := plaquetteAdj_axis_dist i hqr hx (Or.inl rfl)
        simpa only [sqStarDist, SimpleGraph.dist_comm] using hd.trans (by decide : 1 ≤ 2))
  · exact mem_nbhd2_of_sqStarDist_le hxd
      (by
        have hd := plaquetteAdj_axis_dist i hqr hx (Or.inr rfl)
        simpa only [sqStarDist, SimpleGraph.dist_comm] using hd.trans (by decide : 1 ≤ 2))

/-- Adjacent new faces of separated defects have the same creator. This is
the source's no-switching argument along a run (§3.2.1 [`sec:sos-histories`]). -/
theorem separated_defects_adjacent_added_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d e : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (he : e ∈ F) (q r : OrientedReferenceFace)
    (hq : q ∈ axisDefectAddedFaces d) (hr : r ∈ axisDefectAddedFaces e)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) : d = e := by
  by_contra hne
  obtain ⟨x, hx, hxd⟩ : ∃ x, BondEndpoint q.1 x ∧
      axisPlanePoint i x ∈ axisSupportLift i d.support := by
    rcases axisDefect_changedFace_incident d q (Or.inl hq) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨y, hy, hye⟩ : ∃ y, BondEndpoint r.1 y ∧
      axisPlanePoint i y ∈ axisSupportLift i e.support := by
    rcases axisDefect_changedFace_incident e r (Or.inl hr) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  apply hF d hd e he hne _ hxd _ hye
  have hdist := plaquetteAdj_axis_dist i hqr hx hy
  by_cases hxy : axisPlanePoint i x = axisPlanePoint i y
  · exact Or.inl (congrArg QuotientAddGroup.mk hxy)
  · refine Or.inr ⟨_, _, rfl, rfl, hxy, ?_⟩
    rw [sqStarDist_eq_supDist] at hdist
    have hpos : max ((axisPlanePoint i x).1 - (axisPlanePoint i y).1).natAbs
        ((axisPlanePoint i x).2 - (axisPlanePoint i y).2).natAbs ≠ 0 := by
      intro hz
      apply hxy
      have hz' : _ = 0 ∧ _ = 0 := ⟨Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq hz),
        Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq hz)⟩
      exact Prod.ext (by omega) (by omega)
    omega

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- History specialization of the common-face attachment, without an
extra geometric premise (§3.2.1 [`sec:sos-histories`]). -/
theorem history_adjacent_common_mem (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect h) (q r : OrientedReferenceFace)
    (hq : q ∈ axisDefectAddedFaces a.val) (hr : r ∈ orientedReferenceFaces φ.1)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) : r ∈ historyOuterFootprint h a :=
  axisDefect_adjacent_common_mem a.val q r hq hr hqr

/-- Along adjacent new faces of the actual intermediate surface the unique
outer creator cannot change (§3.2.1 [`sec:sos-histories`]). -/
theorem history_adjacent_new_same_creator (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a b : HistoryOuterDefect h) (q r : OrientedReferenceFace)
    (hq : q ∈ axisDefectAddedFaces a.val) (hr : r ∈ axisDefectAddedFaces b.val)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) : a = b :=
  Subtype.ext (separated_defects_adjacent_added_eq h.outerDefects h.outerSeparated
    a.val b.val a.property b.property q r hq hr hqr)

/-- Symmetry of physical edge adjacency, retaining the same elementary square. -/
theorem physicalPlaquetteAdj_symm {b d : Bond}
    (h : TiltedIsing.PlaquetteAdj b d) : TiltedIsing.PlaquetteAdj d b := by
  obtain ⟨hne, c, i, j, hij, hb, hd⟩ := h
  exact ⟨hne.symm, c, i, j, hij, hd, hb⟩

/-- Adjacent intermediate faces have overlapping carriers unless both are
unchanged singleton carriers. This is the local form of replacing every
new-face run by its outer footprint (§3.2.1 [`sec:sos-histories`]). -/
theorem historyFaceCarrier_adjacent (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces h.intermediate)
    (hr : r ∈ orientedReferenceFaces h.intermediate)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    (historyFaceCarrier h q ∩ historyFaceCarrier h r).Nonempty ∨
      (historyFaceCarrier h q = {q} ∧ historyFaceCarrier h r = {r}) := by
  classical
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · by_cases hrφ : r ∈ orientedReferenceFaces φ.1
    · exact Or.inr ⟨historyFaceCarrier_eq_singleton h q ⟨hq, hqφ⟩,
        historyFaceCarrier_eq_singleton h r ⟨hr, hrφ⟩⟩
    · obtain ⟨a, ha, _⟩ := history_unique_creator h r ⟨hr, hrφ⟩
      have hqa := history_adjacent_common_mem h a r q ha hqφ
        (physicalPlaquetteAdj_symm hqr)
      rw [historyFaceCarrier_eq_singleton h q ⟨hq, hqφ⟩,
        historyFaceCarrier_eq_outerFootprint h r ⟨hr, hrφ⟩ a ha]
      exact Or.inl ⟨q, Set.mem_singleton q, hqa⟩
  · obtain ⟨a, ha, _⟩ := history_unique_creator h q ⟨hq, hqφ⟩
    by_cases hrφ : r ∈ orientedReferenceFaces φ.1
    · have hra := history_adjacent_common_mem h a q r ha hrφ hqr
      rw [historyFaceCarrier_eq_outerFootprint h q ⟨hq, hqφ⟩ a ha,
        historyFaceCarrier_eq_singleton h r ⟨hr, hrφ⟩]
      exact Or.inl ⟨r, hra, Set.mem_singleton r⟩
    · obtain ⟨b, hb, _⟩ := history_unique_creator h r ⟨hr, hrφ⟩
      have hab := history_adjacent_new_same_creator h a b q r ha hb hqr
      rw [historyFaceCarrier_eq_outerFootprint h q ⟨hq, hqφ⟩ a ha,
        historyFaceCarrier_eq_outerFootprint h r ⟨hr, hrφ⟩ b hb, ← hab]
      obtain ⟨s, hs⟩ := historyOuterFootprint_nonempty h a
      exact Or.inl ⟨s, hs, hs⟩

end TiltedIsing.Impl.Interface
