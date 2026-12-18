-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicEnlargementShift

/-! # Spatial action on the complete periodic SOS marks and their selection -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {β : ℝ}
  {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
  (B : SosEnlargedCoefficientScales n a b β) (v : Cube)
  (h : twoStepHistory n a b φ hφ)

local notation "h'" => sosLocalityHistoryShift v h
local notation "t" => sosPeriodicTileTranslate n a b (-diagProj v)
local notation "g" => sosLocalityHistoryShift_graphIso v h

/-- The translated base patterns induce an isomorphism of the entire
enlarged overlap graph on an actual complete two-stage history. -/
def sosPeriodicEnlargedHistoryGraphShift :
    sosEnlargedOverlapGraph B h ≃g sosEnlargedOverlapGraph B h' where
  toEquiv := (g).connectedComponentEquiv
  map_rel_iff' := by
    intro A D
    simp only [sosEnlargedOverlapGraph, (g).connectedComponentEquiv.injective.ne_iff,
      sosPeriodicEnlargedPattern_shift, Finset.Nonempty, Finset.mem_inter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨q, hq, hq'⟩
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hq
      obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp hq'
      exact ⟨x, hx, ((t).injective (he'.trans he.symm)) ▸ hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨(t) x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_image.mpr ⟨x, hy, rfl⟩⟩

local notation "G" => sosPeriodicEnlargedHistoryGraphShift B v h

/-- The unions of the actual enlarged components are spatially covariant. -/
theorem sosPeriodicReconstructionPattern_shift
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    sosReconstructionPattern B h' ((G).connectedComponentEquiv A) =
      (sosReconstructionPattern B h A).image t := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  change (sosReconstructionPattern B h' ((G).connectedComponentEquiv A) : Set _) =
    t '' (sosReconstructionPattern B h A : Set _)
  have hmem (C : (historyOverlapGraph h).ConnectedComponent) :
      (g).connectedComponentEquiv C ∈ ((G).connectedComponentEquiv A).supp ↔ C ∈ A.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := G)
  ext s
  simp only [sosReconstructionPattern, Finset.mem_coe, Set.Finite.mem_toFinset,
    sosEnlargedComponentUnion, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨D, hD, hs⟩
    obtain ⟨C, rfl⟩ := (g).connectedComponentEquiv.surjective D
    rw [sosPeriodicEnlargedPattern_shift B v h C] at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨r, ⟨C, (hmem C).mp hD, hr⟩, rfl⟩
  · rintro ⟨r, ⟨C, hC, hr⟩, rfl⟩
    refine ⟨(g).connectedComponentEquiv C, (hmem C).mpr hC, ?_⟩
    rw [sosPeriodicEnlargedPattern_shift B v h C]
    exact Finset.mem_image.mpr ⟨r, hr, rfl⟩

private theorem reconstructionComponent_shift (d : HistoryDefect h) :
    sosReconstructionComponent B h' (g d) =
      (G).connectedComponentEquiv (sosReconstructionComponent B h d) := rfl

/-- A complete periodic mark forgets its orbit representative but keeps
both complete translated transverse supports and both change masks. -/
def sosPeriodicHistoryMarkShift (v : Cube) (m : SosLocalHistoryComponent n a b) :
    SosLocalHistoryComponent n a b where
  pattern := m.pattern.image (sosPeriodicTileTranslate n a b (-diagProj v))
  outer := m.outer.image (fun p => (sosLocalityAxisShift 0 v ⁻¹' p.1, sosLocalitySpinShift v p.2))
  inner := m.inner.image (fun p => (sosLocalityAxisShift 1 v ⁻¹' p.1, sosLocalitySpinShift v p.2))

/-- The complete marks of the actual enlarged components translate with
their component equivalence in the original history. -/
theorem sosPeriodicHistoryMark_shift
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    sosLocalHistoryComponent B h' ((G).connectedComponentEquiv A) =
      sosPeriodicHistoryMarkShift v (sosLocalHistoryComponent B h A) := by
  have ho (d : HistoryOuterDefect h) :
      sosReconstructionComponent B h' (.inl (sosLocalityHistoryShift_outerEquiv v h d)) =
        (G).connectedComponentEquiv (sosReconstructionComponent B h (.inl d)) :=
    reconstructionComponent_shift B v h (.inl d)
  have hi (d : HistoryInnerDefect h) :
      sosReconstructionComponent B h' (.inr (sosLocalityHistoryShift_innerEquiv v h d)) =
        (G).connectedComponentEquiv (sosReconstructionComponent B h (.inr d)) :=
    reconstructionComponent_shift B v h (.inr d)
  unfold sosLocalHistoryComponent sosPeriodicHistoryMarkShift
  congr 1
  · exact sosPeriodicReconstructionPattern_shift B v h A
  · change (_ : Finset (Set (AxisSquareTorus n a b 0) × (Cube → Bool))) = _
    simp only [Finset.image_image]
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨d', hd', rfl⟩
      obtain ⟨d, rfl⟩ := (sosLocalityHistoryShift_outerEquiv v h).surjective d'
      rw [ho] at hd'
      exact ⟨d, (G).connectedComponentEquiv.injective hd', rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨sosLocalityHistoryShift_outerEquiv v h d,
        (ho d).trans (congrArg (G).connectedComponentEquiv hd), rfl⟩
  · change (_ : Finset (Set (AxisSquareTorus n a b 1) × (Cube → Bool))) = _
    simp only [Finset.image_image]
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨d', hd', rfl⟩
      obtain ⟨d, rfl⟩ := (sosLocalityHistoryShift_innerEquiv v h).surjective d'
      rw [hi] at hd'
      exact ⟨d, (G).connectedComponentEquiv.injective hd', rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨sosLocalityHistoryShift_innerEquiv v h d,
        (hi d).trans (congrArg (G).connectedComponentEquiv hd), rfl⟩

private theorem quotientTriangleTranslate_neighbor (u : HexCoord)
    (x : QuotientHexVertex (diagonalLattice n a b)) (i : Fin 3) :
    sosQuotientTriangleTranslate (diagonalLattice n a b) u (quotientNeighbor _ x i) =
      quotientNeighbor _ (sosQuotientTriangleTranslate (diagonalLattice n a b) u x) i := by
  obtain ⟨y, rfl⟩ := quotientHex_surjective (diagonalLattice n a b) x
  rw [quotientNeighbor_mk, sosQuotientTriangleTranslate_project,
    sosQuotientTriangleTranslate_project, quotientNeighbor_mk, lozengeNeighbor_translate]

private theorem periodicPatternSupport_shift (u : HexCoord) (P : Finset (PeriodicTile n a b)) :
    periodicPatternSupport n a b (P.image (sosPeriodicTileTranslate n a b u)) =
      (periodicPatternSupport n a b P).image
        (sosQuotientTriangleTranslate (diagonalLattice n a b) u) := by
  let e := sosQuotientTriangleTranslate (diagonalLattice n a b) u
  let f := sosPeriodicTileTranslate n a b u
  ext x
  simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    change (x = e p.1 ∨ x = quotientNeighbor _ (e p.1) p.2) at hx
    rw [← quotientTriangleTranslate_neighbor] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, ⟨p, hp, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨p, hp, Or.inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl | rfl⟩, rfl⟩
    · exact ⟨f p, ⟨p, hp, rfl⟩, Or.inl rfl⟩
    · exact ⟨f p, ⟨p, hp, rfl⟩, Or.inr (quotientTriangleTranslate_neighbor u p.1 p.2)⟩

/-- Incidence of the complete enlarged component and the query is
preserved by simultaneous spatial translation. -/
theorem sosPeriodicReconstructionPattern_observed_shift
    (A : Finset HexVertex) (C : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    ¬ Disjoint
        (periodicPatternSupport n a b (sosReconstructionPattern B h' ((G).connectedComponentEquiv C)))
        ((A.image (translateHex (-diagProj v))).image (quotientHex (diagonalLattice n a b))) ↔
      ¬ Disjoint (periodicPatternSupport n a b (sosReconstructionPattern B h C))
        (A.image (quotientHex (diagonalLattice n a b))) := by
  let e := sosQuotientTriangleTranslate (diagonalLattice n a b) (-diagProj v)
  have hA : (A.image (translateHex (-diagProj v))).image (quotientHex (diagonalLattice n a b)) =
      (A.image (quotientHex (diagonalLattice n a b))).image e := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun x _ => (sosQuotientTriangleTranslate_project _ _ x).symm)
  rw [hA, sosPeriodicReconstructionPattern_shift, periodicPatternSupport_shift]
  exact not_congr (Finset.disjoint_image e.injective)

/-- The actual periodic readout at a translated triangle window consists
of exactly the full translated enlarged-component marks, including
wrapping components and both constituent families. -/
theorem sosLocalHistoryList_spatialShift
    (A : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    sosLocalHistoryList B
        (A.image (sosQuotientTriangleTranslate (diagonalLattice n a b) (-diagProj v))) h' =
      (sosLocalHistoryList B A h).image (sosPeriodicHistoryMarkShift v) := by
  let e := sosQuotientTriangleTranslate (diagonalLattice n a b) (-diagProj v)
  have he (C : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
      ¬ Disjoint (A.image e)
        (periodicPatternSupport n a b (sosReconstructionPattern B h' ((G).connectedComponentEquiv C))) ↔
      ¬ Disjoint A (periodicPatternSupport n a b (sosReconstructionPattern B h C)) := by
    rw [sosPeriodicReconstructionPattern_shift, periodicPatternSupport_shift]
    exact not_congr (Finset.disjoint_image e.injective)
  ext m
  simp only [sosLocalHistoryList, Finset.mem_image, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, Finset.image_image, Function.comp_apply]
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨C, rfl⟩ := (G).connectedComponentEquiv.surjective D
    exact ⟨C, (he C).mp hD, (sosPeriodicHistoryMark_shift B v h C).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨(G).connectedComponentEquiv C, (he C).mpr hC, sosPeriodicHistoryMark_shift B v h C⟩

end
end TiltedIsing.Impl.Transfer
end
