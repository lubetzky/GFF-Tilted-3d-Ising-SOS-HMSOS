-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCarried
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistoryTranslation

/-! # Translation of periodic tile codes -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Translate the quotient triangle anchor while retaining the tile orientation. -/
def periodicTileShift (n Θ₁ Θ₂ : ℕ+) (z : HexCoord) :
    PeriodicTile n Θ₁ Θ₂ ≃ PeriodicTile n Θ₁ Θ₂ :=
  Equiv.prodCongr (quotientHexShift (diagonalLattice n Θ₁ Θ₂) z) (Equiv.refl _)

/-- Projecting a translated planar edge gives the translated periodic tile. -/
theorem periodicTileShift_project (n Θ₁ Θ₂ : ℕ+) (z : HexCoord)
    (e : HexVertex × HexVertex) :
    periodicTileShift n Θ₁ Θ₂ z (projectPeriodicTile n Θ₁ Θ₂ e) =
      projectPeriodicTile n Θ₁ Θ₂ (translatedEdge z e) := by
  exact sosPeriodicTileTranslate_project n Θ₁ Θ₂ z e

/-- The tile code of a translated oriented face is translated by its diagonal projection. -/
theorem faceTile_shift (n Θ₁ Θ₂ : ℕ+) (u : Cube) (q : OrientedReferenceFace) :
    faceTile n Θ₁ Θ₂ (orientedFaceShift u q) =
      periodicTileShift n Θ₁ Θ₂ (diagProj u) (faceTile n Θ₁ Θ₂ q) := by
  unfold faceTile
  rw [periodicTileShift_project]
  change projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge (q.1.1 + u) q.1.2) = _
  rw [plaquetteEdge_translate]
  rfl

/-- The quotient neighbour operation commutes with translation. -/
theorem quotientNeighbor_shift (L : AddSubgroup HexCoord) (z : HexCoord)
    (v : QuotientHexVertex L) (i : Fin 3) :
    quotientNeighbor L (quotientHexShift L z v) i =
      quotientHexShift L z (quotientNeighbor L v i) := by
  rcases v with ⟨x, b⟩
  cases b <;> simp [quotientNeighbor, quotientHexShift, add_assoc, add_comm, add_left_comm]

/-- Decoding a translated tile translates both of its endpoints. -/
theorem periodicTileEdge_shift (n Θ₁ Θ₂ : ℕ+) (z : HexCoord)
    (q : PeriodicTile n Θ₁ Θ₂) :
    periodicTileEdge n Θ₁ Θ₂ (periodicTileShift n Θ₁ Θ₂ z q) =
      Sym2.map (quotientHexShift (diagonalLattice n Θ₁ Θ₂) z)
        (periodicTileEdge n Θ₁ Θ₂ q) := by
  simp [periodicTileEdge, periodicTileShift, quotientNeighbor_shift]

/-- The unordered pattern of translated tile codes is the translated pattern. -/
theorem periodicTilePattern_shift (n Θ₁ Θ₂ : ℕ+) (z : HexCoord)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicTilePattern n Θ₁ Θ₂ (W.map (periodicTileShift n Θ₁ Θ₂ z).toEmbedding) =
      (periodicTilePattern n Θ₁ Θ₂ W).image
        (Sym2.map (quotientHexShift (diagonalLattice n Θ₁ Θ₂) z)) := by
  ext e
  simp only [periodicTilePattern, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (periodicTileEdge_shift n Θ₁ Θ₂ z q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, periodicTileEdge_shift n Θ₁ Θ₂ z q⟩

/-- Translation of finite families of tile codes. -/
def periodicTileFinsetShift (n Θ₁ Θ₂ : ℕ+) (z : HexCoord) :
    Finset (PeriodicTile n Θ₁ Θ₂) ≃ Finset (PeriodicTile n Θ₁ Θ₂) where
  toFun W := W.map (periodicTileShift n Θ₁ Θ₂ z).toEmbedding
  invFun W := W.map (periodicTileShift n Θ₁ Θ₂ z).symm.toEmbedding
  left_inv W := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, h⟩
      simp only [Equiv.symm_apply_apply] at h
      simpa [h] using ha
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (periodicTileShift n Θ₁ Θ₂ z).symm_apply_apply x⟩
  right_inv W := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, h⟩
      simp only [Equiv.apply_symm_apply] at h
      simpa [h] using ha
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (periodicTileShift n Θ₁ Θ₂ z).apply_symm_apply x⟩

/-- Witness correspondence alone suffices once the tile action is fixed. -/
theorem interfaceWitnessEnlargement_translate_of_tileWitnessCorrespondence
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M))
    (hw : ∀ W, InterfaceWitnessAt U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩)
      (periodicTileFinsetShift n Θ₁ Θ₂ (diagProj u) W) ↔
      InterfaceWitnessAt U β M B W) :
    interfaceWitnessEnlargement U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  apply interfaceWitnessEnlargement_translate_of_witnessCorrespondence U β M M' u hφ B
    (periodicTileFinsetShift n Θ₁ Θ₂ (diagProj u)) hw
  intro W q _
  apply interfaceWitnessCarried_translate_of_pattern M M' u hφ W _
  exact periodicTilePattern_shift n Θ₁ Θ₂ (diagProj u) W

end
end TiltedIsing.Impl.Transfer
