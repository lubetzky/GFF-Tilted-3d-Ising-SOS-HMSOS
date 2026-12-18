-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement

/-! # Transport criteria for the witness enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Equal expanded patterns, witness predicates and carried reference faces give equal
enlargements. The hypotheses isolate the geometric facts needed to transport the gas
between two reference surfaces. -/
theorem interfaceWitnessEnlargement_eq_of_transport {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (D : Finset (InterfaceAtomOf N))
    (hpattern : interfaceExpandedComponentPattern M B = interfaceExpandedComponentPattern N D)
    (hwitness : ∀ W, InterfaceWitnessAt U β M B W ↔ InterfaceWitnessAt U β N D W)
    (hpatch : ∀ W,
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).filter
          (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W)) =
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)).filter
          (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W))) :
    interfaceWitnessEnlargement U β M B = interfaceWitnessEnlargement U β N D := by
  have hex : (∃ W, InterfaceWitnessAt U β M B W) ↔
      (∃ W, InterfaceWitnessAt U β N D W) :=
    exists_congr hwitness
  unfold interfaceWitnessEnlargement
  by_cases hM : ∃ W, InterfaceWitnessAt U β M B W
  · have hN := hex.mp hM
    rw [dif_pos hM, dif_pos hN]
    have hW : Classical.choose hM = Classical.choose hN :=
      interfaceWitnessAt_unique ((hwitness _).mp (Classical.choose_spec hM))
        (Classical.choose_spec hN)
    rw [hpattern, hW, hpatch]
  · have hN : ¬ ∃ W, InterfaceWitnessAt U β N D W := fun h => hM (hex.mpr h)
    rw [dif_neg hM, dif_neg hN]
    exact hpattern

/-- Two witness enlargements agree if witness existence agrees, their deterministic
stack constructions agree, and the two reference patches agree on the carried
faces of every possible witness.  Unlike predicate transport this does not require
transporting the auxiliary witness estimates. -/
theorem interfaceWitnessEnlargement_eq_of_construction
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
    (hpatch : ∀ W,
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).filter
          (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W)) =
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)).filter
          (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W))) :
    interfaceWitnessEnlargement U β M B = interfaceWitnessEnlargement U β N D := by
  unfold interfaceWitnessEnlargement
  by_cases hM : ∃ W, InterfaceWitnessAt U β M B W
  · have hN := hexists.mp hM
    rw [dif_pos hM, dif_pos hN]
    have hW : Classical.choose hM = Classical.choose hN := by
      apply Finset.coe_injective
      rw [(Classical.choose_spec hM).2.1.construction,
        (Classical.choose_spec hN).2.1.construction, hconstruction]
    rw [hpattern, hW, hpatch]
  · have hN : ¬ ∃ W, InterfaceWitnessAt U β N D W := fun h => hM (hexists.mpr h)
    rw [dif_neg hM, dif_neg hN]
    exact hpattern

/-- In the admissible regime, witness existence is exactly the low-cost
condition. This reduces the existence hypothesis in enlargement transport to
transport of the component pattern and energy. -/
theorem interfaceWitnessAt_exists_iff_lowCost :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (B : Finset (InterfaceAtomOf M)),
        InterfaceAtomsCompatible B →
        ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
          ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
            Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ((∃ W, InterfaceWitnessAt U β M B W) ↔ InterfaceExpandedComponentLowCost β M B) := by
  obtain ⟨β₀, hβ₀⟩ := interface_witnessAt_exists
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ M B hcompat hconn hsys
  constructor
  · rintro ⟨W, hW⟩
    exact hW.1
  · exact hβ₀ U β hβ M B hcompat hconn hsys

end
end TiltedIsing.Impl.Interface
