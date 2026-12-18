-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessBranchLocality

/-! # The deterministic witness in an enlargement

For transport across embedded charts it is useful to specify the witness rather
than compare the dependent choices in the definition (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §4 [`sec:model-grassmann`]). The construction field makes that witness unique.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Any witness satisfying the construction clause computes the enlargement. -/
theorem interfaceWitnessEnlargement_mem_iff_of_witness
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M))
    {W : Finset (PeriodicTile n Θ₁ Θ₂)} (hW : InterfaceWitnessAt U β M B W)
    (q : InterfaceFaceOf n Θ₁ Θ₂) :
    q ∈ interfaceWitnessEnlargement U β M B ↔
      q ∈ interfaceExpandedComponentPattern M B ∨
        (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
          InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) := by
  obtain ⟨W', hW', hiff⟩ := interfaceWitnessEnlargement_of_witness U β M B ⟨W, hW⟩
  rw [interfaceWitnessAt_unique hW' hW] at hiff
  exact hiff q

/-- The six-class family uses the same fixed geometric constant for all
perturbations. -/
theorem interfaceSixClassFamily_eq_of_perturbation
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    interfaceSixClassFamily U β n Θ₁ Θ₂ = interfaceSixClassFamily V β n Θ₁ Θ₂ := by
  rfl

/-- The witness predicate itself does not depend on the perturbation parameter. -/
theorem interfaceWitnessAt_iff_of_perturbation
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (W : Finset (PeriodicTile n Θ₁ Θ₂)) :
    InterfaceWitnessAt U β M B W ↔ InterfaceWitnessAt V β M B W := by
  rfl

/-- The concrete enlargement is independent of the perturbation parameter. -/
theorem interfaceWitnessEnlargement_eq_of_perturbation
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) :
    interfaceWitnessEnlargement U β M B = interfaceWitnessEnlargement V β M B := by
  by_cases h : ∃ W, InterfaceWitnessAt U β M B W
  · obtain ⟨W, hW⟩ := h
    have hV : InterfaceWitnessAt V β M B W :=
      (interfaceWitnessAt_iff_of_perturbation U V β M B W).mp hW
    ext q
    rw [interfaceWitnessEnlargement_mem_iff_of_witness U β M B hW q,
      interfaceWitnessEnlargement_mem_iff_of_witness V β M B hV q]
  · have hV : ¬ ∃ W, InterfaceWitnessAt V β M B W := by
      intro h'
      obtain ⟨W, hW⟩ := h'
      exact h ⟨W, (interfaceWitnessAt_iff_of_perturbation U V β M B W).mpr hW⟩
    unfold interfaceWitnessEnlargement
    rw [dif_neg h, dif_neg hV]

end
end TiltedIsing.Impl.Interface
