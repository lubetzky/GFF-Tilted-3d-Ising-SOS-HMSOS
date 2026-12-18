-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarTube
public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargementTest
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.RG.HmsosRgGeometricLift
import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes

/-! # Lifting a complete retained row to a selected diagonal component -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem rowStep_adj (J : StraightRow) (k : ℕ) :
    honeycomb.Adj (J.tile k).1 (J.tile (k + 1)).2 ∨
      honeycomb.Adj (J.tile k).2 (J.tile (k + 1)).1 := by
  obtain ⟨p, a, d, len⟩ := J
  fin_cases a <;> fin_cases d
  · left
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨2, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩
  · left
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨1, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩
  · right
    apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨2, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩
  · right
    apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨0, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩
  · left
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨1, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩
  · right
    apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    exact ⟨0, by
      apply congrArg whiteVertex
      apply Prod.ext <;> simp [StraightRow.tile, rowStep, honeycombNeighborCoord, Prod.add_def, Prod.sub_def, add_nsmul] <;> omega⟩

private theorem rowTile_in_liftSupport {n a b : ℕ+}
    (P : TorusPartialMatching (diagonalLattice n a b))
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (J : StraightRow) (k : ℕ) (hk : projectPeriodicTile n a b (J.tile k) ∈ Q) :
    (J.tile k).1 ∈ P.liftSupport ∧ (J.tile k).2 ∈ P.liftSupport := by
  let e := J.tile k
  let q := projectPeriodicTile n a b e
  let π := quotientHex (diagonalLattice n a b)
  have h (v : HexVertex) (hv : v = e.1 ∨ v = e.2) : v ∈ P.liftSupport := by
    change π v ∈ P.support
    rw [hQ]
    have hp : π v ∈ periodicTileEdge n a b q := by
      rw [periodicTileEdge_project n a b e (J.tile_adj k).1]
      exact Sym2.mem_iff.mpr (hv.imp (congrArg π) (congrArg π))
    exact (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ Q _).mpr
      ⟨q, hk, by simpa only [periodicTileEdge, Sym2.mem_iff] using hp⟩
  exact ⟨h e.1 (Or.inl rfl), h e.2 (Or.inr rfl)⟩

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The complete quotient row is represented over the selected diagonal
-- component by one period translate, with all tile codes preserved.
theorem auxiliaryLiftFirst_row_has_periodTranslate_in_component {n a b : ℕ+}
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (root : P.liftSupport)
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (J : StraightRow) (hJ : 0 < J.length)
    (hrow : ∀ k : Fin J.length, projectPeriodicTile n a b (J.tile k.val) ∈ Q) :
    ∃ d ∈ diagonalLattice n a b,
      let J' := translatedRow d J
      (∀ k : Fin J.length, projectPeriodicTile n a b (J'.tile k.val) =
        projectPeriodicTile n a b (J.tile k.val)) ∧
      ∀ e ∈ J'.tiles, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root := by
  let e := J.tile 0
  let π := quotientHex (diagonalLattice n a b)
  have hq : π e.1 ∈ P.support :=
    (rowTile_in_liftSupport P Q hQ J 0 (hrow ⟨0, hJ⟩)).1
  obtain ⟨v, hv, he⟩ := liftComponent_projects_onto_support P hP root hq
  obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff _ v e.1).mp he
  let d := v.1 - e.1.1
  let J' := translatedRow d J
  have hzero : (J'.tile 0).1 = v := by
    rw [translatedRow_tile]
    exact Prod.ext (by change e.1.1 + (v.1 - e.1.1) = v.1; abel) hcolor.symm
  have hproj (k : Fin J.length) : projectPeriodicTile n a b (J'.tile k.val) =
      projectPeriodicTile n a b (J.tile k.val) := by
    rw [translatedRow_tile]
    exact projectPeriodicTile_translate_period d hd _ rfl
  refine ⟨d, hd, hproj, ?_⟩
  have support (k : ℕ) (hk : k < J.length) :=
    rowTile_in_liftSupport P Q hQ J' k ((hproj ⟨k, hk⟩).symm ▸ hrow ⟨k, hk⟩)
  have all (k : ℕ) (hk : k < J.length) :
      (J'.tile k).1 ∈ P.liftComponent root ∧ (J'.tile k).2 ∈ P.liftComponent root := by
    induction k with
    | zero =>
      have hs := support 0 hk
      have hb := hzero.symm ▸ hv
      exact ⟨hb, liftComponent_closed P root hb hs.2 (J'.tile_adj 0).1⟩
    | succ k ih =>
      have hs := support (k + 1) hk
      obtain ⟨hb, hw⟩ := ih (by omega)
      rcases rowStep_adj J' k with h | h
      · have hv := liftComponent_closed P root hb hs.2 h
        exact ⟨liftComponent_closed P root hv hs.1 (J'.tile_adj (k + 1)).1.symm, hv⟩
      · have hv := liftComponent_closed P root hw hs.1 h
        exact ⟨hv, liftComponent_closed P root hv hs.2 (J'.tile_adj (k + 1)).1⟩
  rintro e' he'
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he'
  exact all k (Finset.mem_range.mp hk)

private theorem auxiliaryTile_periodTranslate (S : InterfaceMatchingSector)
    {d : HexCoord} (hd : d ∈ diagonalLattice S.n S.Θ₁ S.Θ₂)
    {e : HexVertex × HexVertex} (he : e ∈ surfacePlaquetteImage (auxiliaryReference S)) :
    translatedEdge d e ∈ surfacePlaquetteImage (auxiliaryReference S) ∧
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (translatedEdge d e) =
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ e := by
  have hb := (surfacePlaquetteImage_black_white _ he).1
  have h := projectPeriodicTile_translate_period d hd e hb
  refine ⟨?_, h⟩
  apply auxiliaryLiftFirst_EnlargementWindow_subset S (canonicalMatchingTiles S.matching) Finset.Subset.rfl
  have hmem : projectPeriodicTile S.n S.Θ₁ S.Θ₂ e ∈ canonicalMatchingTiles S.matching := by
    rw [← Finset.mem_coe, ← auxiliaryReference_tileImage]
    exact ⟨e, he, rfl⟩
  refine ⟨honeycomb_translate_adj d ((auxiliaryMatchingSurface_perfect S).1 e he), hb, ?_⟩
  rwa [h]

private theorem projectedAuxiliaryTube_subset_of_periodTranslate
    (S : InterfaceMatchingSector) {d : HexCoord} (hd : d ∈ diagonalLattice S.n S.Θ₁ S.Θ₂)
    (J : StraightRow) (R : ℝ) :
    projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) J R ⊆
      projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) (translatedRow d J) R := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨hT, u, hu, hcore⟩ :=
    (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen J R) e).mp he
  obtain ⟨ht, hp⟩ := auxiliaryTile_periodTranslate S hd hT
  refine ⟨translatedEdge d e, ?_, hp⟩
  apply (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _) _).mpr
  exact ⟨ht, u + realHex d, (lozengeRegion_translate_mem d e u).mpr hu,
    (rowBallUnion_translate_mem d J R u).mpr hcore⟩

/-- Choosing a representative of the retained row on a diagonal component
preserves the quotient tube on an actual auxiliary tiling, including
tilings with a frozen sorting direction. -/
theorem auxiliaryLiftFirst_projectedTube_eq_of_periodTranslate
    (S : InterfaceMatchingSector) {d : HexCoord} (hd : d ∈ diagonalLattice S.n S.Θ₁ S.Θ₂)
    (J : StraightRow) (R : ℝ) :
    projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) (translatedRow d J) R =
      projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) J R := by
  refine Set.Subset.antisymm ?_ (projectedAuxiliaryTube_subset_of_periodTranslate S hd J R)
  have h := projectedAuxiliaryTube_subset_of_periodTranslate S
    ((diagonalLattice S.n S.Θ₁ S.Θ₂).neg_mem hd) (translatedRow d J) R
  simpa only [translatedRow, add_neg_cancel_right] using h

end
end TiltedIsing.Impl.RG
