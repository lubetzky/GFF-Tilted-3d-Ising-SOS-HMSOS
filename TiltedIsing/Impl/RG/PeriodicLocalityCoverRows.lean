-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalitySortingRotation

/-! # Identifying the actual complete-wall covers

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Sorting-last wall rows list heights from top to bottom;
physical sorting-first rows list them from bottom to top. Their finite
sets of actual lozenges, and their lengths, agree after rotation.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Sorting the actual reference last recovers its original column heights. -/
theorem columnHeight_sortSpin_eq_height {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    TiltedIsing.columnHeight φ.sortSpin x = φ.height x := by
  rw [← charge_column_eq_columnHeight]
  change charge (fun z => φ.spin (z,x.1,x.2)) = φ.height x
  simp_rw [φ.graph]
  exact charge_graphColumn (φ.height x)

/-- The actual planar and physical wall lengths coincide, including
empty stacks. -/
theorem footprintStackRow_length_eq_physical {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) (d : Fin 2) :
    (footprintStackRow φ.sortSpin (x,d)).length = (φ.wallRow x d).length := by
  simp only [footprintStackRow,PeriodicFootprintReference.wallRow,columnHeight_sortSpin_eq_height]
  rfl

/-- The complete wall's finite set is independent of which endpoint
starts its enumeration. This identifies the actual cover rows, not merely
their cardinalities (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem footprintStackRow_rotated_tiles {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) (d : Fin 2) :
    (footprintStackRow φ.sortSpin (x,d)).tiles.image sortingRotateEdge =
      (φ.wallRow x d).tiles := by
  classical
  rw [footprintStackRow_tiles,Finset.image_image]
  have hneighbor : footprintStackNeighbor x d = sortingNeighbor x d := rfl
  have hlevel : footprintStackLevels φ.sortSpin (x,d) =
      Finset.Ico (φ.height (sortingNeighbor x d)) (φ.height x) := by
    simp only [footprintStackLevels,columnHeight_sortSpin_eq_height,hneighbor]
  rw [hlevel]
  have htile (z : ℤ) : sortingRotateEdge (plaquetteEdge
      (footprintStackBond (x,d) z).1 (footprintStackBond (x,d) z).2) =
      plaquetteEdge (z,x.1,x.2) (if d = 0 then 1 else 2) := by
    rw [← plaquetteEdge_sortingRotate]
    fin_cases d <;> rfl
  ext e
  simp only [Finset.mem_image,Finset.mem_Ico,StraightRow.tiles,Finset.mem_range]
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    let k := (z - φ.height (sortingNeighbor x d)).toNat
    have hk : k < (φ.wallRow x d).length := by
      dsimp [k,PeriodicFootprintReference.wallRow]
      omega
    refine ⟨k,hk,?_⟩
    rw [Function.comp_apply,φ.wallRow_tile,htile]
    congr 2
    dsimp [k]
    omega
  · rintro ⟨k,hk,rfl⟩
    have hle := φ.height_neighbor_le x d
    have hkk : (k : ℤ) < φ.height x - φ.height (sortingNeighbor x d) := by
      dsimp [PeriodicFootprintReference.wallRow] at hk
      omega
    refine ⟨φ.height (sortingNeighbor x d)+k,⟨by omega,by omega⟩,?_⟩
    rw [Function.comp_apply,htile,φ.wallRow_tile]

/-- Every actual singleton dot also agrees under the sorting rotation,
the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem footprintStackDot_rotated {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    sortingRotateEdge (plaquetteEdge (footprintStackDot φ.sortSpin x).1
      (footprintStackDot φ.sortSpin x).2) =
      surfacePlaquetteEdge φ.spin (φ.dot x) := by
  rw [← plaquetteEdge_sortingRotate]
  simp only [footprintStackDot,columnHeight_sortSpin_eq_height]
  rfl

end
end TiltedIsing.Impl.RG

