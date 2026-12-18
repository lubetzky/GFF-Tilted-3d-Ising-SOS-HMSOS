-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessHighCostPeriod
public import TiltedIsing.Impl.Interface.InterfaceWitnessChosen

/-! # Enlargement comparison across periods

The branch comparison for the enlargement at §4 [`sec:model-grassmann`]. In the
low-cost branch the constructed witnesses must have corresponding carried
reference faces; that geometric transport remains an explicit hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Corresponding faces have the same enlargement membership when their
expanded patterns correspond and the low-cost witnesses carry corresponding
reference faces. -/
theorem interfaceWitnessEnlargement_mem_iff_of_period_correspondence
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (q : InterfaceFaceOf n Θ₁ Θ₂) (q' : InterfaceFaceOf n' Θ₁' Θ₂')
    (hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card)
    (hexcess : interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B')
    (hpattern : q ∈ interfaceExpandedComponentPattern M B ↔
      q' ∈ interfaceExpandedComponentPattern M' B')
    (hlow : InterfaceExpandedComponentLowCost β M B →
      ∃ (W : Finset (PeriodicTile n Θ₁ Θ₂)) (W' : Finset (PeriodicTile n' Θ₁' Θ₂')),
        InterfaceWitnessAt U β M B W ∧ InterfaceWitnessAt V β M' B' W' ∧
        ((q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
          InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) ↔
         (q' ∈ interfacePositiveBudgetReferencePatch n' Θ₁' Θ₂' (interfaceReferenceSurface M') ∧
          InterfaceFaceCarriedBy (periodicTilePattern n' Θ₁' Θ₂' W') q'))) :
    q ∈ interfaceWitnessEnlargement U β M B ↔ q' ∈ interfaceWitnessEnlargement V β M' B' := by
  by_cases h : InterfaceExpandedComponentLowCost β M B
  · obtain ⟨W, W', hW, hW', hcarry⟩ := hlow h
    rw [interfaceWitnessEnlargement_mem_iff_of_witness U β M B hW q,
      interfaceWitnessEnlargement_mem_iff_of_witness V β M' B' hW' q']
    exact or_congr hpattern hcarry
  · exact interfaceWitnessEnlargement_mem_iff_of_highCost_correspondence U V β M M' B B'
      q q' hcard hexcess hpattern h

/-- A face equivalence transports the whole enlargement when the branch data
correspond at every face. -/
theorem interfaceWitnessEnlargement_map_eq_of_period_correspondence
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (e : InterfaceFaceOf n Θ₁ Θ₂ ≃ InterfaceFaceOf n' Θ₁' Θ₂')
    (hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card)
    (hexcess : interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B')
    (hpattern : ∀ q, q ∈ interfaceExpandedComponentPattern M B ↔
      e q ∈ interfaceExpandedComponentPattern M' B')
    (hlow : InterfaceExpandedComponentLowCost β M B →
      ∃ (W : Finset (PeriodicTile n Θ₁ Θ₂)) (W' : Finset (PeriodicTile n' Θ₁' Θ₂')),
        InterfaceWitnessAt U β M B W ∧ InterfaceWitnessAt V β M' B' W' ∧
        ∀ q, (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
          InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) ↔
         (e q ∈ interfacePositiveBudgetReferencePatch n' Θ₁' Θ₂' (interfaceReferenceSurface M') ∧
          InterfaceFaceCarriedBy (periodicTilePattern n' Θ₁' Θ₂' W') (e q))) :
    (interfaceWitnessEnlargement U β M B).map e.toEmbedding =
      interfaceWitnessEnlargement V β M' B' := by
  ext q'
  obtain ⟨q, rfl⟩ := e.surjective q'
  rw [Finset.mem_map_equiv, e.symm_apply_apply]
  apply interfaceWitnessEnlargement_mem_iff_of_period_correspondence U V β M M' B B'
    q (e q) hcard hexcess (hpattern q)
  intro h
  obtain ⟨W, W', hW, hW', hc⟩ := hlow h
  exact ⟨W, W', hW, hW', hc q⟩

end
end TiltedIsing.Impl.Interface
