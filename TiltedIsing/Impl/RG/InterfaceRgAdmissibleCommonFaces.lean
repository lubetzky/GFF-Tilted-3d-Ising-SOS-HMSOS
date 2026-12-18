-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleChoice
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualSums
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleReindex
public import TiltedIsing.Impl.Sos.SmallLocalityLiftAlignment

/-! # Reference agreement on common physical faces -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- A connected pattern in both actual reference matchings has physical face
windows related by a single diagonal translation. -/
theorem interfaceRgActualReference_faceWindow_alignment
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ, sosLocalityFaceShift (K,K,K) ''
        sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P := by
  have htiles (A : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (hA : P ∈ canonicalCompletionPatterns
        (physicalFootprintReference (interfaceReferenceSurface A)
          (sosPhysicalImageReference_monotone A)).matching.descend) :
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
        surfacePlaquetteImage (interfaceReferenceSurface A).1 := by
    intro q hq
    exact canonicalMatchingTiles_subset_reference _
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 (Finset.mem_coe.mp hq))
  exact sosSmallLocality_faceWindow_intrinsicTranslation
    (hφ := sosPhysicalImageReference_monotone M)
    (hψ := sosPhysicalImageReference_monotone N) P (htiles M hM) (htiles N hN)
    (Finset.mem_filter.mp hM).2

/-- Decoding a torus tile pattern against an actual reference always produces
faces in that reference's positive-budget patch. -/
theorem interfaceRgPatternFaces_subset_referencePatch
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) := by
  intro q hq
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
  change s.1 ∈ (↑(interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
    (interfaceReferenceSurface M)) : Set _)
  rw [interfacePositiveBudgetReferencePatch_coe]
  exact s.2

/-- The portion of a tile pattern decoded to the same physical face in two
actual references has identical corrected gas coefficients and envelopes. -/
theorem interfaceRgCommonDecodedFaces_coeff_envelope_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let Q := interfaceRgPatternFaces M P ∩ interfaceRgPatternFaces N P
        (interfaceMarkedGasData U hn M β t).coeff Q =
          (interfaceMarkedGasData U hn N β t).coeff Q ∧
        (interfaceMarkedGasData U hn M β t).envelope Q =
          (interfaceMarkedGasData U hn N β t).envelope Q := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_commonPatch_coeff_envelope_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hs
  apply hβ₀ U β hβ hn M N t
  · intro q hq
    exact interfaceRgPatternFaces_subset_referencePatch M P (Finset.mem_inter.mp hq).1
  · intro q hq
    exact interfaceRgPatternFaces_subset_referencePatch N P (Finset.mem_inter.mp hq).2
  · exact hs

/-- When the two actual references decode a pattern to the same physical faces,
the full-pattern corrected coefficients and absolute envelopes agree. -/
theorem interfaceRgDecodedFaces_coeff_envelope_eq_of_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        interfaceRgPatternFaces M P = interfaceRgPatternFaces N P →
        (interfaceMarkedGasData U hn M β t).coeff (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).coeff (interfaceRgPatternFaces N P) ∧
        (interfaceMarkedGasData U hn M β t).envelope (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).envelope (interfaceRgPatternFaces N P) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgCommonDecodedFaces_coeff_envelope_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hs hfaces
  have h := hβ₀ U β hβ hn M N t P hs
  simpa [← hfaces] using h

/-- Equal actual reference surfaces decode each pattern to the same faces. -/
theorem interfaceRgPatternFaces_eq_of_referenceSurface_eq
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (h : interfaceReferenceSurface M = interfaceReferenceSurface N) :
    interfaceRgPatternFaces M P = interfaceRgPatternFaces N P := by
  exact interfaceRgSurfacePatternFaces_eq_of_eq
    (sosPhysicalImageReference_monotone M) (sosPhysicalImageReference_monotone N) P h

/-- Equal actual reference surfaces have equal corrected coefficients and envelopes. -/
theorem interfaceRgReferenceSurface_coeff_envelope_eq_of_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        interfaceReferenceSurface M = interfaceReferenceSurface N →
        (interfaceMarkedGasData U hn M β t).coeff (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).coeff (interfaceRgPatternFaces N P) ∧
        (interfaceMarkedGasData U hn M β t).envelope (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).envelope (interfaceRgPatternFaces N P) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgDecodedFaces_coeff_envelope_eq_of_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hs h
  exact hβ₀ U β hβ hn M N t P hs (interfaceRgPatternFaces_eq_of_referenceSurface_eq M N P h)

/-- At the empty pattern, the actual reference constructions agree. -/
theorem interfaceRgEmptyPattern_coeff_envelope_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        (interfaceMarkedGasData U hn M β t).coeff ∅ =
          (interfaceMarkedGasData U hn N β t).coeff ∅ ∧
        (interfaceMarkedGasData U hn M β t).envelope ∅ =
          (interfaceMarkedGasData U hn N β t).envelope ∅ := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgDecodedFaces_coeff_envelope_eq_of_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t hs
  have he (A : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceRgPatternFaces A ∅ = ∅ := by
    simp [interfaceRgPatternFaces]
  have h := hβ₀ U β hβ hn M N t ∅ hs (by rw [he M, he N])
  simpa only [he] using h

end
end TiltedIsing.Impl.RG
