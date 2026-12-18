-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasWitnessLocalTransport
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassTiles

/-! # Local reference patch transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- A common face patch containing all carried faces on both references identifies the
filtered patches used in witness enlargement. -/
theorem interfaceReferencePatch_filter_eq_of_common_faces
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (E : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hPM : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
    (hPN : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hM : ∀ q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M),
      InterfaceFaceCarriedBy E q → q ∈ P)
    (hN : ∀ q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
      InterfaceFaceCarriedBy E q → q ∈ P) :
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).filter
        (InterfaceFaceCarriedBy E) =
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)).filter
        (InterfaceFaceCarriedBy E) := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hc⟩
    exact ⟨hPN (hM q hq hc), hc⟩
  · rintro ⟨hq, hc⟩
    exact ⟨hPM (hN q hq hc), hc⟩

/-- If the witness tiles belong to the tiles of a face patch, every reference
face carried by the witness belongs to that patch. -/
theorem interfaceCarriedFace_mem_of_tiles_subset
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (W : Finset (PeriodicTile n Θ₁ Θ₂))
    (hW : W ⊆ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) P)
    (q : InterfaceFaceOf n Θ₁ Θ₂)
    (hq : q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
    (hc : InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) : q ∈ P := by
  let φ := interfaceReferenceSurface M
  let hφ := sosPhysicalImageReference_monotone M
  have hq' : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    have h := hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  let s : SosStackCoverTile n Θ₁ Θ₂ φ := ⟨q, hq'⟩
  have htiling : (↑W : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
    intro x hx
    exact faceSetTiles_subset_tiling (φ := φ) (hφ := hφ) P (hW hx)
  have ht := tile_mem_of_carried (hφ := hφ) hφ s htiling hc
  obtain ⟨s', hs', heq⟩ := mem_faceSetTiles.mp (hW ht)
  have hs : s' = s := sosStackCoverTileToPeriodicTile_injective (hφ := hφ) heq
  simpa [hs, s] using hs'

/-- A common face patch whose tiles contain the witness on both references
identifies the carried reference faces. -/
theorem interfaceReferencePatch_filter_eq_of_common_face_tiles
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hPM : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
    (hPN : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hWM : W ⊆ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) P)
    (hWN : W ⊆ faceSetTiles (interfaceReferenceSurface N)
      (sosPhysicalImageReference_monotone N) P) :
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).filter
        (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W)) =
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)).filter
        (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W)) := by
  apply interfaceReferencePatch_filter_eq_of_common_faces M N _ P hPM hPN
  · intro q hq hc
    exact interfaceCarriedFace_mem_of_tiles_subset M P W hWM q hq hc
  · intro q hq hc
    exact interfaceCarriedFace_mem_of_tiles_subset N P W hWN q hq hc

/-- A common face patch containing the tiles of each actual witness supplies the
local patch hypothesis for transport of the witness enlargement. -/
theorem interfaceWitnessEnlargement_eq_of_common_face_tiles
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (D : Finset (InterfaceAtomOf N))
    (hpattern : interfaceExpandedComponentPattern M B = interfaceExpandedComponentPattern N D)
    (hexists : (∃ W, InterfaceWitnessAt U β M B W) ↔
      (∃ W, InterfaceWitnessAt U β N D W))
    (hconstruction :
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
        (familyTiles B) (fun i : ↥(familyPieces B) => i.1) (historyLength β) (historyRadius β) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface N).1)
        (familyTiles D) (fun i : ↥(familyPieces D) => i.1) (historyLength β) (historyRadius β))
    (hpatch : ∀ W, InterfaceWitnessAt U β M B W →
      ∃ P : Finset (InterfaceFaceOf n Θ₁ Θ₂),
        P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
        P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) ∧
        W ⊆ faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P ∧
        W ⊆ faceSetTiles (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N) P) :
    interfaceWitnessEnlargement U β M B = interfaceWitnessEnlargement U β N D := by
  apply interfaceWitnessEnlargement_eq_of_local_construction U β M N B D hpattern hexists hconstruction
  intro W hW
  obtain ⟨P, hPM, hPN, hWM, hWN⟩ := hpatch W hW
  exact interfaceReferencePatch_filter_eq_of_common_face_tiles M N W P hPM hPN hWM hWN

end
end TiltedIsing.Impl.Interface
