-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel
public import TiltedIsing.Impl.Sos.SmallLocalityGraphTranslation
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import TiltedIsing.Impl.Sos.StackCoverExcess

/-! # Spatial transport of SOS periodic footprints and readout windows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Translation of a torus triangle, preserving its color. -/
def sosQuotientTriangleTranslate (L : AddSubgroup HexCoord) (u : HexCoord) :
    QuotientHexVertex L ≃ QuotientHexVertex L where
  toFun q := (q.1 + QuotientAddGroup.mk u, q.2)
  invFun q := (q.1 - QuotientAddGroup.mk u, q.2)
  left_inv q := by simp
  right_inv q := by simp

theorem sosQuotientTriangleTranslate_project (L : AddSubgroup HexCoord)
    (u : HexCoord) (q : HexVertex) :
    sosQuotientTriangleTranslate L u (quotientHex L q) =
      quotientHex L (translateHex u q) := by
  simp [sosQuotientTriangleTranslate, quotientHex, translateHex, ← QuotientAddGroup.mk_add,
    add_comm]

/-- Translation of a torus tile, preserving its orientation. -/
def sosPeriodicTileTranslate (n a b : ℕ+) (u : HexCoord) :
    PeriodicTile n a b ≃ PeriodicTile n a b :=
  (sosQuotientTriangleTranslate (diagonalLattice n a b) u).prodCongr (Equiv.refl _)

theorem sosPeriodicTileTranslate_project (n a b : ℕ+) (u : HexCoord)
    (e : HexVertex × HexVertex) :
    sosPeriodicTileTranslate n a b u (projectPeriodicTile n a b e) =
      projectPeriodicTile n a b (translatedEdge u e) := by
  rcases e with ⟨p, q⟩
  have ho := edgeOrientation_translateSurfaceEdge u p q
  simp only [sosPeriodicTileTranslate, translatedEdge, projectPeriodicTile,
    Equiv.prodCongr_apply, ho]
  cases hp : p.2 <;> simp [hp, sosQuotientTriangleTranslate_project, translateHex]

/-- Projecting a translated face set commutes with the spatial torus action. -/
theorem sosPeriodicFaceTiles_shift {n a b : ℕ+} (v : Cube) (S : Set OrientedReferenceFace) :
    sosLocalityFacePeriodicTile n a b '' (sosLocalityFaceShift v ⁻¹' S) =
      sosPeriodicTileTranslate n a b (-diagProj v) '' (sosLocalityFacePeriodicTile n a b '' S) := by
  ext t
  have he (q : OrientedReferenceFace) :
      sosLocalityFacePeriodicTile n a b q =
        sosPeriodicTileTranslate n a b (-diagProj v)
          (sosLocalityFacePeriodicTile n a b (sosLocalityFaceShift v q)) := by
    unfold sosLocalityFacePeriodicTile
    rw [sosPeriodicTileTranslate_project]
    change projectPeriodicTile n a b (plaquetteEdge q.1.1 q.1.2) =
      projectPeriodicTile n a b (translatedEdge (-diagProj v) (plaquetteEdge (q.1.1 + v) q.1.2))
    rw [← translatedEdge_plaquette, add_sub_cancel_right]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨sosLocalityFaceShift v q, hq, rfl⟩, (he q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨(sosLocalityFaceShift v).symm q, ?_, ?_⟩
    · simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hq
    · simpa only [Equiv.apply_symm_apply] using he ((sosLocalityFaceShift v).symm q)

/-- Actual base-component quotient tiles translate with the carried-overlap
graph, including components with winding support (§6 [`sec:transfer`]). -/
theorem sosPeriodicBaseComponentTiles_shift {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (v : Cube) (h : twoStepHistory n a b φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) =
      (sosStackCoverComponentPeriodicTiles h C).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  apply Finset.coe_injective
  rw [Finset.coe_image, sosSmallLocality_componentTiles_eq_faces,
    sosSmallLocality_componentTiles_eq_faces, sosLocalityHistoryShift_componentFootprint]
  exact sosPeriodicFaceTiles_shift v _

private theorem axisDefectShift_excess {n a b : ℕ+} {i : Fin 3}
    {τ : Cube → Bool} (v : Cube) (d : AxisTorusDefect n a b i τ)
    (ht : ∃ M : ℕ, τ ∈ TiltedIsing.tiltedConfigs n a b M) (hd : AntitoneIn 2 d.configuration) :
    (axisTorusDefectExcess (sosLocalityAxisDefectShift v d hd) : ℝ) =
      (axisTorusDefectExcess d : ℝ) := by
  rw [axisTorusDefectExcess_eq, axisTorusDefectExcess_eq]
  let hc : PeriodicTorusSurface n a b :=
    ⟨d.configuration, by obtain ⟨M, hM, _⟩ := d.periodicBubbleFree; exact ⟨M, hM⟩⟩
  let R : PeriodicTorusSurface n a b := ⟨τ, ht⟩
  exact congrArg₂ (fun x y : ℕ => (x : ℝ) - (y : ℝ))
    (sosLocalitySurfaceShift_isingEnergy v hc) (sosLocalitySurfaceShift_isingEnergy v R)

/-- The actual excess allocated to one base component is preserved
by the spatial reindexing of its outer and inner defects. -/
theorem sosPeriodicBaseComponentExcess_shift {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (v : Cube) (h : twoStepHistory n a b φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosComponentTotalExcess (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) =
      sosComponentTotalExcess h C := by
  let g := sosLocalityHistoryShift_graphIso v h
  let e := sosLocalityHistoryShift_defectEquiv v h
  rw [sosComponentTotalExcess_eq_sum_memberExcess, sosComponentTotalExcess_eq_sum_memberExcess]
  unfold sosComponentMemberExcessSum
  symm
  apply Fintype.sum_equiv e
  intro d
  have hmem : e d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    ((g.connectedComponentEquiv C).mem_supp_iff _).trans
      ((SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
        (φ := g) (v := d) (C := C)).trans
        (C.mem_supp_iff _).symm)
  have he : sosHistoryMemberExcess (sosLocalityHistoryShift v h) (e d) =
      sosHistoryMemberExcess h d := by
    simp only [sosHistoryMemberExcess_eq_historyDefectExcess]
    cases d with
    | inl x =>
      change (TiltedIsing.isingEnergy n
        (sosLocalityAxisDefectShift v x.1 (sosLocalityHistory_outerDefect_vertical h x.1 x.2)).configuration : ℝ) -
          TiltedIsing.isingEnergy n (sosLocalitySpinShift v φ.1) =
        (TiltedIsing.isingEnergy n x.1.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1
      simpa only [axisTorusDefectExcess_eq] using
        axisDefectShift_excess v x.1 φ.property (sosLocalityHistory_outerDefect_vertical h x.1 x.2)
    | inr x =>
      change (TiltedIsing.isingEnergy n
        (sosLocalityAxisDefectShift v x.1 (sosLocalityHistory_innerDefect_vertical h x.1 x.2)).configuration : ℝ) -
          TiltedIsing.isingEnergy n (sosLocalitySpinShift v h.intermediate) =
        (TiltedIsing.isingEnergy n x.1.configuration : ℝ) - TiltedIsing.isingEnergy n h.intermediate
      simpa only [axisTorusDefectExcess_eq] using
        axisDefectShift_excess v x.1 h.intermediatePeriodic
          (sosLocalityHistory_innerDefect_vertical h x.1 x.2)
  change (if d ∈ C.supp then sosHistoryMemberExcess h d else 0) =
    if e d ∈ (g.connectedComponentEquiv C).supp then
      sosHistoryMemberExcess (sosLocalityHistoryShift v h) (e d) else 0
  by_cases hm : d ∈ C.supp
  · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm), he]
  · rw [ite_eq_right hm, ite_eq_right (hmem.not.mpr hm)]

/-- The high-excess branch of the actual SOS enlargement translates
as a quotient tile pattern (§6 [`sec:transfer`]). -/
theorem sosPeriodicEnlargedPattern_shift_of_highExcess {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β)
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (v : Cube) (h : twoStepHistory n a b φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (hhigh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C) :
    sosEnlargedComponentPattern B (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) =
      (sosEnlargedComponentPattern B h C).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  have htiles := sosPeriodicBaseComponentTiles_shift v h C
  have hexcess := sosPeriodicBaseComponentExcess_shift v h C
  have hcard := Finset.card_image_of_injective (sosStackCoverComponentPeriodicTiles h C)
    (sosPeriodicTileTranslate n a b (-diagProj v)).injective
  have hh : ((sosStackCoverComponentPeriodicTiles (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C)).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess (sosLocalityHistoryShift v h)
          ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) := by
    rw [htiles, hcard, hexcess]
    exact hhigh
  unfold sosEnlargedComponentPattern
  rw [dite_eq_left hhigh, dite_eq_left hh]
  exact htiles

end
end TiltedIsing.Impl.Transfer
end
