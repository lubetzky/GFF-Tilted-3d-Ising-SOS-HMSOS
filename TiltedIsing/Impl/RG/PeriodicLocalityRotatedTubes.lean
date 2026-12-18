-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityRotationGeometry
public import TiltedIsing.Impl.RG.PeriodicLocalityCoverRows

/-! # Transporting actual straight tubes under sorting rotation

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Open ball cores and their positive-area tiling closures
rotate together. The argument uses the open-core closure test and
does not impose any embedding condition on radius-R balls.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The reference's actual planar tiling rotates to its physical tiling. -/
theorem surfacePlaquetteImage_sortingRotate {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    surfacePlaquetteImage φ.spin = sortingRotateEdge '' surfacePlaquetteImage φ.sortSpin := by
  apply Set.Subset.antisymm
  · rintro e ⟨q,rfl⟩
    refine ⟨surfacePlaquetteEdge φ.sortSpin (periodicPlanarFace φ q),⟨_,rfl⟩,?_⟩
    have h := plaquetteEdge_sortingRotate (periodicPlanarFace φ q).val.1
      (periodicPlanarFace φ q).val.2
    change surfacePlaquetteEdge φ.spin (φ.sortFace (periodicPlanarFace φ q)) = _ at h
    simpa only [sortFace_periodicPlanarFace,surfacePlaquetteEdge] using h.symm
  · rintro e ⟨_,⟨q,rfl⟩,rfl⟩
    refine ⟨φ.sortFace q,?_⟩
    exact plaquetteEdge_sortingRotate q.val.1 q.val.2

/-- A row's open ball core depends only on its actual tiles and is
transported isometrically by sorting rotation, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem rowBallUnion_sortingRotation_mem (J K : StraightRow)
    (hK : K.tiles = J.tiles.image sortingRotateEdge) (R : ℝ) (x : DiagonalPoint) :
    sortingPlaneRotation x ∈ rowBallUnion K R ↔ x ∈ rowBallUnion J R := by
  classical
  simp only [rowBallUnion,triangularBallUnion,Set.mem_iUnion]
  constructor
  · rintro ⟨c,⟨e,he,rfl⟩,hx⟩
    rw [hK] at he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rw [lozengeCenter_sortingRotateEdge] at hx
    have hx' : x ∈ triangularBall (lozengeCenter f) R := by
      simpa only [triangularBall,Set.mem_setOf_eq,triangularDistanceSq_sortingRotation] using hx
    exact ⟨lozengeCenter f,⟨f,hf,rfl⟩,hx'⟩
  · rintro ⟨c,⟨e,he,rfl⟩,hx⟩
    refine ⟨lozengeCenter (sortingRotateEdge e),⟨sortingRotateEdge e,?_,rfl⟩,?_⟩
    · rw [hK]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    · rw [lozengeCenter_sortingRotateEdge]
      simpa only [triangularBall,Set.mem_setOf_eq,triangularDistanceSq_sortingRotation] using hx

/-- The actual straight-tube closure commutes with sorting rotation.
The proof uses points of the whole closed rhombi and the open-core test,
so boundaries do not become an unproved measure-zero exception. -/
theorem straightTube_sortingRotation_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (J K : StraightRow)
    (hK : K.tiles = J.tiles.image sortingRotateEdge) (R : ℝ)
    (e : HexVertex × HexVertex) :
    sortingRotateEdge e ∈ straightTube (surfacePlaquetteImage φ.spin) K R ↔
      e ∈ straightTube (surfacePlaquetteImage φ.sortSpin) J R := by
  change sortingRotateEdge e ∈ tilingClosure _ _ ↔ e ∈ tilingClosure _ _
  rw [mem_tilingClosure_open_iff _ (rowBallUnion_isOpen K R),
    mem_tilingClosure_open_iff _ (rowBallUnion_isOpen J R)]
  have hsurf : sortingRotateEdge e ∈ surfacePlaquetteImage φ.spin ↔
      e ∈ surfacePlaquetteImage φ.sortSpin := by
    rw [surfacePlaquetteImage_sortingRotate φ]
    constructor
    · rintro ⟨f,hf,he⟩
      exact sortingRotateEdge_injective he ▸ hf
    · intro he
      exact ⟨e,he,rfl⟩
  rw [hsurf]
  constructor
  · rintro ⟨he,x,hxe,hx⟩
    rw [lozengeRegion_sortingRotateEdge] at hxe
    obtain ⟨y,hy,rfl⟩ := hxe
    exact ⟨he,y,hy,(rowBallUnion_sortingRotation_mem J K hK R y).mp hx⟩
  · rintro ⟨he,x,hxe,hx⟩
    refine ⟨he,sortingPlaneRotation x,?_,
      (rowBallUnion_sortingRotation_mem J K hK R x).mpr hx⟩
    rw [lozengeRegion_sortingRotateEdge]
    exact ⟨x,hxe,rfl⟩

/-- In particular, the two actual complete-wall tubes agree after
sorting rotation, including the empty-row case, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem footprintStackRow_straightTube_rotated {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) (d : Fin 2)
    (R : ℝ) (e : HexVertex × HexVertex) :
    sortingRotateEdge e ∈ straightTube (surfacePlaquetteImage φ.spin) (φ.wallRow x d) R ↔
      e ∈ straightTube (surfacePlaquetteImage φ.sortSpin)
        (footprintStackRow φ.sortSpin (x,d)) R :=
  straightTube_sortingRotation_mem φ _ _ (footprintStackRow_rotated_tiles φ x d).symm R e

end
end TiltedIsing.Impl.RG

