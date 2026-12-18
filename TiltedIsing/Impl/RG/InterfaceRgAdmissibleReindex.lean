-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternRestriction
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCoefficient
public import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Reindexing interface gas patterns by matching tiles -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- A supported face pattern becomes a connected subpattern of the reference matching. -/
theorem interfaceMarkedGas_supported_to_canonical
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hP : P ∈ interfaceMarkedGasSupportedPatterns M) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P ∈
      canonicalCompletionPatterns
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend := by
  have hp := Finset.mem_filter.mp hP
  have href : (↑P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := Finset.mem_powerset.mp hp.1 (Finset.mem_coe.mp hq)
    exact (interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ (interfaceReferenceSurface M)) ▸ h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
  · intro q hq
    exact referenceTiles_subset_canonicalMatching _ (faceSetTiles_subset_tiling P hq)
  · rw [periodicPatternSupport_faceSetTiles href]
    exact hp.2.2

/-- A connected subpattern of the reference matching decodes to a supported face pattern. -/
theorem interfaceMarkedGas_canonical_to_supported
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend) :
    interfaceRgPatternFaces M P ∈ interfaceMarkedGasSupportedPatterns M := by
  have hp := Finset.mem_filter.mp hP
  have hsub := Finset.mem_powerset.mp hp.1
  have htiles : (↑P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
      surfacePlaquetteImage (interfaceReferenceSurface M).1 := by
    intro q hq
    exact canonicalMatchingTiles_subset_reference _ (hsub (Finset.mem_coe.mp hq))
  have href : (↑(interfaceRgPatternFaces M P) : Set _) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact s.2
  have hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (interfaceRgPatternFaces M P) : Set _)).Connected := by
    rw [← periodicPatternSupport_faceSetTiles (hφ := sosPhysicalImageReference_monotone M) href,
      faceSetTiles_interfaceRgPatternFaces M P htiles]
    exact hp.2
  have hne : (interfaceRgPatternFaces M P).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he] at hconn
    have ⟨v⟩ := hconn.nonempty
    simpa [interfaceFaceFootprint] using v.2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, hne, hconn⟩
  intro q hq
  have h := href (Finset.mem_coe.mpr hq)
  change q ∈ (↑(interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
    (interfaceReferenceSurface M)) : Set _) 
  rw [interfacePositiveBudgetReferencePatch_coe]
  exact h

/-- Supported face patterns and connected subpatterns of the matching have the same index set. -/
theorem interfaceMarkedGas_supportedPatterns_image :
    (interfaceMarkedGasSupportedPatterns M).image
      (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) =
    canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend := by
  ext P
  constructor
  · intro h
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h
    exact interfaceMarkedGas_supported_to_canonical M Q hQ
  · intro hP
    have hp := Finset.mem_filter.mp hP
    have htiles : (↑P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
        surfacePlaquetteImage (interfaceReferenceSurface M).1 := by
      intro q hq
      exact canonicalMatchingTiles_subset_reference _
        (Finset.mem_powerset.mp hp.1 (Finset.mem_coe.mp hq))
    exact Finset.mem_image.mpr ⟨interfaceRgPatternFaces M P,
      interfaceMarkedGas_canonical_to_supported M P hP,
      faceSetTiles_interfaceRgPatternFaces M P htiles⟩

/-- Reindexing a supported family preserves the triangle-disjointness test. -/
theorem interfaceMarkedGas_supported_disjoint_tiles
    (P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hP : P ∈ interfaceMarkedGasSupportedPatterns M)
    (hQ : Q ∈ interfaceMarkedGasSupportedPatterns M) :
    Disjoint (periodicPatternSupport n Θ₁ Θ₂
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P))
      (periodicPatternSupport n Θ₁ Θ₂
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q)) ↔
    Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q) := by
  have href (R : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (hR : R ∈ interfaceMarkedGasSupportedPatterns M) :
      (↑R : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1 (Finset.mem_coe.mp hq)
    exact (interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ (interfaceReferenceSurface M)) ▸ h
  rw [periodicPatternSupport_faceSetTiles (hφ := sosPhysicalImageReference_monotone M) (href P hP),
    periodicPatternSupport_faceSetTiles (hφ := sosPhysicalImageReference_monotone M) (href Q hQ)]

end
end TiltedIsing.Impl.RG
