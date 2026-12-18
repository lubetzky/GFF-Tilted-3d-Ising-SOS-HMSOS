-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCoverInverse
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCarried

/-! # Reduction of enlargement covariance to witness correspondence -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Translation of finite tile sets as an equivalence. -/
def interfaceTileFinsetTranslation (n a b : ℕ+) (z : HexCoord) :
    Finset (PeriodicTile n a b) ≃ Finset (PeriodicTile n a b) where
  toFun := periodicTileFinsetShift n a b z
  invFun := periodicTileFinsetShift n a b (-z)
  left_inv := interfacePeriodicTileFinsetShift_neg n a b z
  right_inv W := by
    simpa using interfacePeriodicTileFinsetShift_neg n a b (-z) W

/-- A nonpositive radius excludes a witness because its fatness clause requires
a positive half-radius. -/
theorem interfaceWitnessAt_false_of_radius_nonpos
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b)
    (B : Finset (InterfaceAtomOf M)) (W : Finset (PeriodicTile n a b))
    (hR : historyRadius β ≤ 0) : ¬ InterfaceWitnessAt U β M B W := by
  intro h
  obtain ⟨_, hr, _⟩ := h.2.1.fatness
  linarith

/-- At nonpositive radius, the enlargement is just the expanded pattern. -/
theorem interfaceWitnessEnlargement_eq_pattern_of_radius_nonpos
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b)
    (B : Finset (InterfaceAtomOf M)) (hR : historyRadius β ≤ 0) :
    interfaceWitnessEnlargement U β M B = interfaceExpandedComponentPattern M B := by
  unfold interfaceWitnessEnlargement
  rw [dif_neg]
  rintro ⟨W, hW⟩
  exact interfaceWitnessAt_false_of_radius_nonpos U β M B W hR hW

/-- Enlargement covariance holds at nonpositive radius. -/
theorem interfaceWitnessEnlargement_translate_of_radius_nonpos
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) (hR : historyRadius β ≤ 0) :
    interfaceWitnessEnlargement U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n a b) u).toEmbedding := by
  rw [interfaceWitnessEnlargement_eq_pattern_of_radius_nonpos U β M' _ hR,
    interfaceWitnessEnlargement_eq_pattern_of_radius_nonpos U β M B hR]
  exact interfaceExpandedComponentPattern_translate M M' u hφ B

/-- Once witness membership is transported, the enlargement itself is transported. -/
theorem interfaceWitnessEnlargement_translate_of_witnessAt
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M))
    (hw : ∀ W, InterfaceWitnessAt U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩)
      (periodicTileFinsetShift n a b (diagProj u) W) ↔ InterfaceWitnessAt U β M B W) :
    interfaceWitnessEnlargement U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n a b) u).toEmbedding := by
  apply interfaceWitnessEnlargement_translate_of_witnessCorrespondence U β M M' u hφ B
    (interfaceTileFinsetTranslation n a b (diagProj u)) hw
  intro W q _
  apply interfaceWitnessCarried_translate_of_pattern M M' u hφ W _
  exact periodicTilePattern_shift n a b (diagProj u) W

end
end TiltedIsing.Impl.Transfer
