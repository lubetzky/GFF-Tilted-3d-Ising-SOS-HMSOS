-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowCost

/-! # Reduction of witness-enlargement covariance -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A correspondence of witnesses and their carried reference faces transports the enlargement. -/
theorem interfaceWitnessEnlargement_translate_of_witnessCorrespondence
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M))
    (t : Finset (PeriodicTile n Θ₁ Θ₂) ≃ Finset (PeriodicTile n Θ₁ Θ₂))
    (hw : ∀ W, InterfaceWitnessAt U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) (t W) ↔
      InterfaceWitnessAt U β M B W)
    (hc : ∀ W q, InterfaceWitnessAt U β M B W →
      ((quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u q ∈
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M') ∧
        InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ (t W))
          (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u q)) ↔
      (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
        InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q))) :
    interfaceWitnessEnlargement U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  let e := quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u
  have hex : (∃ W, InterfaceWitnessAt U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) W) ↔
      ∃ W, InterfaceWitnessAt U β M B W := by
    constructor
    · rintro ⟨W, hW⟩
      exact ⟨t.symm W, (hw _).mp (by simpa using hW)⟩
    · rintro ⟨W, hW⟩
      exact ⟨t W, (hw W).mpr hW⟩
  by_cases h : ∃ W, InterfaceWitnessAt U β M B W
  · obtain ⟨W, hW, hiff⟩ := interfaceWitnessEnlargement_of_witness U β M B h
    obtain ⟨W', hW', hiff'⟩ := interfaceWitnessEnlargement_of_witness U β M' _ (hex.mpr h)
    have heq : W' = t W := interfaceWitnessAt_unique hW' ((hw W).mpr hW)
    subst W'
    ext q
    obtain ⟨r, rfl⟩ := e.surjective q
    rw [hiff']
    have hm : e r ∈ (interfaceWitnessEnlargement U β M B).map e.toEmbedding ↔
        r ∈ interfaceWitnessEnlargement U β M B := by
      constructor
      · intro hmem
        obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hmem
        exact (e.injective he) ▸ hx
      · intro hr
        exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
    change _ ↔ e r ∈ (interfaceWitnessEnlargement U β M B).map e.toEmbedding
    rw [hm, hiff]
    have hp := interfaceExpandedComponentPattern_translate M M' u hφ B
    dsimp only at hp
    rw [hp]
    have hpat : e r ∈ (interfaceExpandedComponentPattern M B).map e.toEmbedding ↔
        r ∈ interfaceExpandedComponentPattern M B := by
      constructor
      · intro hm
        obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hm
        exact (e.injective he) ▸ hx
      · intro hr
        exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
    change (e r ∈ (interfaceExpandedComponentPattern M B).map e.toEmbedding ∨ _) ↔ _
    rw [hpat]
    exact or_congr Iff.rfl (hc W r hW)
  · have h' := fun (hW : ∃ W, InterfaceWitnessAt U β M' (B.map
        ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) W) => h (hex.mp hW)
    unfold interfaceWitnessEnlargement
    rw [dif_neg h', dif_neg h]
    exact interfaceExpandedComponentPattern_translate M M' u hφ B

end
end TiltedIsing.Impl.Transfer
