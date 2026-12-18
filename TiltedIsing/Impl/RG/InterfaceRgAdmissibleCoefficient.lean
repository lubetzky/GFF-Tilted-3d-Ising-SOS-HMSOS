-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasGeometry
public import TiltedIsing.Impl.RG.HmsosRgAssemblyData

/-! # Corrected interface gas coefficients on torus patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Decode a periodic tile pattern in a specified monotone reference surface. -/
def interfaceRgSurfacePatternFaces (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  ((Finset.univ : Finset (SosStackCoverTile n Θ₁ Θ₂ φ)).filter
    (fun s => sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈ P)).image Subtype.val

/-- Equal reference surfaces have the same decoded faces. -/
theorem interfaceRgSurfacePatternFaces_eq_of_eq
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    (hψ : IsMonotoneSurface ψ.1) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (h : φ = ψ) : interfaceRgSurfacePatternFaces φ hφ P =
      interfaceRgSurfacePatternFaces ψ hψ P := by
  subst ψ
  rfl

/-- Reference faces whose associated tiles are in a periodic pattern. -/
def interfaceRgPatternFaces (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  ((Finset.univ : Finset (SosStackCoverTile n Θ₁ Θ₂ (interfaceReferenceSurface M))).filter
    (fun s => sosStackCoverTileToPeriodicTile (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) s ∈ P)).image Subtype.val

/-- Decoding tiles of reference faces recovers those faces. -/
theorem interfaceRgPatternFaces_faceSetTiles (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hQ : (↑Q : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) :
    interfaceRgPatternFaces M (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q) = Q := by
  ext q
  simp only [interfaceRgPatternFaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', hs', heq⟩ := mem_faceSetTiles.mp hs
    have : s' = s := sosStackCoverTileToPeriodicTile_injective heq
    subst s'
    exact hs'
  · intro hq
    refine ⟨⟨q, hQ hq⟩, ?_, rfl⟩
    exact mem_faceSetTiles.mpr ⟨⟨q, hQ hq⟩, hq, rfl⟩

/-- Decoding and re-encoding a pattern contained in the reference tiling preserves the pattern. -/
theorem faceSetTiles_interfaceRgPatternFaces (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (↑P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
      (interfaceRgPatternFaces M P) = P := by
  ext t
  rw [mem_faceSetTiles]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hs
    have : s' = s := Subtype.ext heq
    subst s'
    exact (Finset.mem_filter.mp hs').2
  · intro ht
    have ht' := hP (Finset.mem_coe.mpr ht)
    rw [← sosStackCoverTileToPeriodicTile_range (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M)] at ht'
    obtain ⟨s, rfl⟩ := ht'
    refine ⟨s, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

/-- Reference-face decoding preserves the size of every pattern in the reference tiling. -/
theorem interfaceRgPatternFaces_card (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (↑P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1) :
    (interfaceRgPatternFaces M P).card = P.card := by
  have href : (↑(interfaceRgPatternFaces M P) : Set _) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact s.2
  have h := faceSetTiles_card (hφ := sosPhysicalImageReference_monotone M) href
  rw [faceSetTiles_interfaceRgPatternFaces M P hP] at h
  exact h.symm

/-- The corrected gas coefficient restricted to patterns of the specified reference tiling. -/
def interfaceRgPeriodicCoefficient (β t : ℝ) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  if (↑P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1 then
    interfaceMarkedPatternCoefficient U hn M β t (interfaceRgPatternFaces M P)
  else 0

/-- The sector-restricted corrected coefficient on generic torus patterns with these periods. -/
def interfaceRgTorusCoefficient (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) : ℝ :=
  interfaceRgPeriodicCoefficient U hn M β t (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)

/-- On tile sets of reference faces, the corrected periodic coefficient is the gas coefficient. -/
theorem interfaceRgPeriodicCoefficient_faceSetTiles (β t : ℝ)
    (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hQ : (↑Q : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) :
    interfaceRgPeriodicCoefficient U hn M β t (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q) = interfaceMarkedPatternCoefficient U hn M β t Q := by
  simp only [interfaceRgPeriodicCoefficient, if_pos (faceSetTiles_subset_tiling Q)]
  rw [interfaceRgPatternFaces_faceSetTiles M Q hQ]

/-- Thin absolute gas envelope on the generic torus pattern carrier. -/
def interfaceRgTorusThinEnvelope (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) : ℝ≥0∞ :=
  if (↑(hmsosRgPattern T n Θ₁ Θ₂ hL P.1) : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1 then
    interfaceGasThinEnvelope U hn M β t (2 * historyBudget β) (6 * (C₀ : ℝ))
      (historyThinThreshold β) (interfaceRgPatternFaces M (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
  else 0

/-- Fat absolute gas envelope on the generic torus pattern carrier. -/
def interfaceRgTorusFatEnvelope (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) : ℝ≥0∞ :=
  if (↑(hmsosRgPattern T n Θ₁ Θ₂ hL P.1) : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1 then
    interfaceGasFatEnvelope U hn M β t (2 * historyBudget β) (6 * (C₀ : ℝ))
      (historyThinThreshold β) (interfaceRgPatternFaces M (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
  else 0

/-- The corrected generic torus coefficient is dominated by its two absolute envelopes. -/
theorem interfaceRgTorusCoefficient_le_envelopes (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) :
    ENNReal.ofReal |interfaceRgTorusCoefficient U hn M β t T hL P| ≤
      interfaceRgTorusThinEnvelope U hn M β t T hL P +
        interfaceRgTorusFatEnvelope U hn M β t T hL P := by
  unfold interfaceRgTorusCoefficient interfaceRgPeriodicCoefficient interfaceRgTorusThinEnvelope
    interfaceRgTorusFatEnvelope
  split_ifs with h
  · exact interfaceMarkedPatternCoefficient_le_split U hn M β t _ _ _ _
  · simp

end
end TiltedIsing.Impl.RG
