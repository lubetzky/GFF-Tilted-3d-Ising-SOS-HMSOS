-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicFootprint

/-! # Spatial translation of complete periodic walls and their tubes

See the proof of Proposition 3.10 [`prop:periodic-witness`]; §4.1.1 [`sec:canonical-extension`]. Whole rows and positive-area tiling
closures translate before quotient projection. The statement includes
wrapping tubes and does not assume an embedded support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- Sorting heights retain their actual charge shift under translation. -/
theorem periodicReferenceSortedShift_sortingHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (x : Square) :
    (periodicReferenceSortedShift φ v).height x = φ.height (x+(v.1,v.2.1))-v.2.2 := by
  have h := congrArg (fun h : QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂) => h.1 x)
    (periodicReferenceSortedShift_height φ v)
  exact h

/-- A complete wall row translates as a whole, retaining its length
and orientation. -/
theorem periodicReferenceSortedShift_wallRow {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (x : Square) (d : Fin 2) :
    (periodicReferenceSortedShift φ v).wallRow x d =
      translatedRow (-diagProj (footprintSortCube v)) (φ.wallRow (x+(v.1,v.2.1)) d) := by
  have hn : sortingNeighbor (x+(v.1,v.2.1)) d = sortingNeighbor x d+(v.1,v.2.1) := by
    unfold sortingNeighbor
    abel
  cases d using Fin.cases with
  | zero =>
    simp only [PeriodicFootprintReference.wallRow,translatedRow,
      periodicReferenceSortedShift_sortingHeight]
    congr 1 <;> simp [sortingNeighbor,diagProj,footprintSortCube,Prod.add_def,add_assoc,add_comm,add_left_comm] <;>
      first | omega | (apply Prod.ext <;> omega)
  | succ d =>
    have hd : d = 0 := Subsingleton.elim _ _
    subst d
    simp only [PeriodicFootprintReference.wallRow,translatedRow,
      periodicReferenceSortedShift_sortingHeight]
    congr 1 <;> simp [sortingNeighbor,diagProj,footprintSortCube,Prod.add_def,add_assoc,add_comm,add_left_comm] <;>
      first | omega | (apply Prod.ext <;> omega)

/-- Actual projected straight-tube closures commute with arbitrary
spatial translations, including all wrapping tubes. -/
theorem projectedTube_latticeShift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube) (J : StraightRow) (R : ℝ) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (periodicReferenceSortedShift φ v).spin)
        (translatedRow (-diagProj (footprintSortCube v)) J) R =
      canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v) ''
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R := by
  let w := footprintSortCube v
  let δ := -diagProj w
  have hd : δ = sortingTranslation (-diagProj v) := by
    ext <;> simp [δ,w,diagProj,footprintSortCube,sortingTranslation] <;> ring
  have hm (e : HexVertex × HexVertex) :
      translatedEdge δ e ∈ straightTube (surfacePlaquetteImage (periodicReferenceSortedShift φ v).spin)
        (translatedRow δ J) R ↔ e ∈ straightTube (surfacePlaquetteImage φ.spin) J R :=
    straightTube_latticeShift_mem w (periodicPhysicalPlanarReference φ) J R e
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨e,he,rfl⟩ := ht
    obtain ⟨f,rfl⟩ := (edgeTranslationEquiv δ).surjective e
    refine ⟨_,⟨f,(hm f).mp he,rfl⟩,?_⟩
    change canonicalTileTranslation n Θ₁ Θ₂ (-diagProj v) (projectPeriodicTile n Θ₁ Θ₂ f) =
      projectPeriodicTile n Θ₁ Θ₂ (translatedEdge δ f)
    rw [hd]
    exact (physicalProjection_translate (-diagProj v) f).symm
  · intro t ht
    obtain ⟨_,⟨e,he,rfl⟩,rfl⟩ := ht
    refine ⟨translatedEdge δ e,(hm e).mpr he,?_⟩
    rw [hd]
    exact physicalProjection_translate (-diagProj v) e

end
end TiltedIsing.Impl.RG
