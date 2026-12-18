-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleReindex

/-! # Collections of interface patterns and matching patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section
local instance interfaceRgCollectionsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The encoding of supported face patterns is injective. -/
theorem interfaceMarkedGas_supported_tile_inj
    {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : P ∈ interfaceMarkedGasSupportedPatterns M)
    (hQ : Q ∈ interfaceMarkedGasSupportedPatterns M)
    (h : faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P =
      faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q) : P = Q := by
  have href (R : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (hR : R ∈ interfaceMarkedGasSupportedPatterns M) :
      (↑R : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h' := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1 (Finset.mem_coe.mp hq)
    exact (interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ (interfaceReferenceSurface M)) ▸ h'
  have := congrArg (interfaceRgPatternFaces M) h
  simpa only [interfaceRgPatternFaces_faceSetTiles M P (href P hP),
    interfaceRgPatternFaces_faceSetTiles M Q (href Q hQ)] using this

/-- Encoding a disjoint supported family yields a canonical completion collection. -/
theorem interfaceMarkedGas_collection_to_canonical
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hS : S ⊆ interfaceMarkedGasSupportedPatterns M)
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q)) :
    S.image (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) ∈
      canonicalCompletionCollections
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact interfaceMarkedGas_supported_to_canonical M Q (hS hQ)
  · intro P hP Q hQ hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    apply (interfaceMarkedGas_supported_disjoint_tiles M P' Q' (hS hP') (hS hQ')).mpr
    exact hd P' hP' Q' hQ' (fun he => hne (congrArg _ he))

/-- Every canonical collection decodes to a disjoint supported face family. -/
theorem interfaceMarkedGas_canonical_collection_decode
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend) :
    ∃ S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      S ⊆ interfaceMarkedGasSupportedPatterns M ∧
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
        Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q)) ∧
      S.image (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)) = F := by
  have hf := Finset.mem_filter.mp hF
  have hmem (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ F) :
      P ∈ canonicalCompletionPatterns
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend :=
    Finset.mem_powerset.mp hf.1 hP
  have hencode (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ F) :
      faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        (interfaceRgPatternFaces M P) = P := by
    apply faceSetTiles_interfaceRgPatternFaces
    intro q hq
    exact canonicalMatchingTiles_subset_reference _
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (hmem P hP)).1 (Finset.mem_coe.mp hq))
  refine ⟨F.image (interfaceRgPatternFaces M), ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact interfaceMarkedGas_canonical_to_supported M Q (hmem Q hQ)
  · intro P hP Q hQ hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    apply (interfaceMarkedGas_supported_disjoint_tiles M _ _
      (interfaceMarkedGas_canonical_to_supported M P' (hmem P' hP'))
      (interfaceMarkedGas_canonical_to_supported M Q' (hmem Q' hQ'))).mp
    rw [hencode P' hP', hencode Q' hQ']
    exact hf.2 hP' hQ' (fun he => hne (congrArg _ he))
  · ext P
    constructor
    · intro hP
      obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp hP
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
      rw [hencode R hR] at he
      exact he ▸ hR
    · intro hP
      exact Finset.mem_image.mpr ⟨interfaceRgPatternFaces M P,
        Finset.mem_image.mpr ⟨P, hP, rfl⟩, hencode P hP⟩

/-- Disjoint families of supported face patterns. -/
def interfaceMarkedGasCollections : Finset (Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))) :=
  (interfaceMarkedGasSupportedPatterns M).powerset.filter (fun S =>
    ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q))

/-- Face encoding maps the disjoint gas collections onto the canonical collections. -/
theorem interfaceMarkedGas_collections_image :
    (interfaceMarkedGasCollections M).image (fun S => S.image
      (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) ) =
    canonicalCompletionCollections
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend := by
  ext F
  constructor
  · intro h
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    have hs := Finset.mem_filter.mp hS
    exact interfaceMarkedGas_collection_to_canonical M S (Finset.mem_powerset.mp hs.1) hs.2
  · intro hF
    obtain ⟨S, hs, hd, he⟩ := interfaceMarkedGas_canonical_collection_decode M F hF
    exact Finset.mem_image.mpr ⟨S,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hd⟩, he⟩

/-- Encoding is injective on supported collections. -/
theorem interfaceMarkedGas_collection_encoding_inj
    {S T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))}
    (hS : S ⊆ interfaceMarkedGasSupportedPatterns M)
    (hT : T ⊆ interfaceMarkedGasSupportedPatterns M)
    (he : S.image (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) =
      T.image (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M))) : S = T := by
  ext P
  constructor <;> intro hp
  · have hm : faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P ∈
        T.image (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨P, hp, rfl⟩
    obtain ⟨Q, hq, hqeq⟩ := Finset.mem_image.mp hm
    have := interfaceMarkedGas_supported_tile_inj M (hT hq) (hS hp) hqeq
    simpa [this] using hq
  · have hm : faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P ∈
        S.image (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) := by
      rw [he]
      exact Finset.mem_image.mpr ⟨P, hp, rfl⟩
    obtain ⟨Q, hq, hqeq⟩ := Finset.mem_image.mp hm
    have := interfaceMarkedGas_supported_tile_inj M (hS hq) (hT hp) hqeq
    simpa [this] using hq

/-- A finite sum over disjoint gas collections reindexes to canonical collections. -/
theorem interfaceMarkedGas_collection_sum_reindex
    (f : Finset (Finset (PeriodicTile n Θ₁ Θ₂)) → ℝ) :
    (∑ S ∈ interfaceMarkedGasCollections M,
      f (S.image (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)))) =
    ∑ F ∈ canonicalCompletionCollections
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend, f F := by
  rw [← interfaceMarkedGas_collections_image M]
  symm
  apply Finset.sum_image
  intro S hS T hT he
  exact interfaceMarkedGas_collection_encoding_inj M
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) he

/-- On a supported collection, the periodic coefficient product is the gas product. -/
theorem interfaceMarkedGas_collection_product
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (β t : ℝ)
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hS : S ⊆ interfaceMarkedGasSupportedPatterns M) :
    (∏ P ∈ S.image (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M)), interfaceRgPeriodicCoefficient U hn M β t P) =
    ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P := by
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro P hP
    apply interfaceRgPeriodicCoefficient_faceSetTiles
    intro q hq
    have h := Finset.mem_powerset.mp (Finset.mem_filter.mp (hS hP)).1 (Finset.mem_coe.mp hq)
    exact (interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ (interfaceReferenceSurface M)) ▸ h
  · intro P hP Q hQ he
    exact interfaceMarkedGas_supported_tile_inj M (hS hP) (hS hQ) he

/-- The restricted gas pattern completion equals the canonical matching-pattern sum. -/
theorem interfaceMarkedGas_patternCompletion_eq_canonical
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (β t : ℝ) :
    (∑' S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0) =
    ∑ F ∈ canonicalCompletionCollections
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend,
      ∏ P ∈ F, interfaceRgPeriodicCoefficient U hn M β t P := by
  rw [interfaceMarkedGas_patternCompletion_restrict_support U hn M β t]
  calc
    _ = ∑ S ∈ interfaceMarkedGasCollections M,
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P := by
          simp only [interfaceMarkedGasCollections, Finset.sum_filter]
    _ = ∑ S ∈ interfaceMarkedGasCollections M,
        ∏ P ∈ S.image (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)), interfaceRgPeriodicCoefficient U hn M β t P := by
          apply Finset.sum_congr rfl
          intro S hS
          exact (interfaceMarkedGas_collection_product M U hn β t S
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).symm
    _ = _ := interfaceMarkedGas_collection_sum_reindex M
      (fun F => ∏ P ∈ F, interfaceRgPeriodicCoefficient U hn M β t P)

/-- The corrected canonical matching-pattern sum is positive at large activity parameter. -/
theorem interfaceRgPeriodicCompletion_pos
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      0 < ∑ F ∈ canonicalCompletionCollections
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend,
        ∏ P ∈ F, interfaceRgPeriodicCoefficient U hn M β t P := by
  obtain ⟨t₀, ht₀⟩ := interfaceMarkedGas_patternCompletion_pos U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M
  rw [← interfaceMarkedGas_patternCompletion_eq_canonical M U hn β t]
  exact ht₀ t ht β hn M

end
end TiltedIsing.Impl.RG
