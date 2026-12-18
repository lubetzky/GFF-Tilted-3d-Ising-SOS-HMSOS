-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasEnlargementTransport

/-! # Local reference-patch criterion for witness transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Equality of carried faces is only needed for the actual common witness,
not for arbitrary patterns. This isolates the local patch comparison needed
by the enlargement transport. -/
theorem interfaceWitnessEnlargement_eq_of_local_construction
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
    rw [hpattern, hW]
    exact congrArg _ (hpatch _ (hW ▸ Classical.choose_spec hM))
  · have hN : ¬ ∃ W, InterfaceWitnessAt U β N D W := fun h => hM (hexists.mpr h)
    rw [dif_neg hM, dif_neg hN]
    exact hpattern

end
end TiltedIsing.Impl.Interface
