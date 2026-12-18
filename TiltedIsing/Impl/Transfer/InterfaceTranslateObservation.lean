-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateSurfaceDatum
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRegroup
public import TiltedIsing.Impl.Transfer.InterfaceTranslateIsolated

/-! # Translation of the encoder's observed groups -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Regrouping enlarged components commutes with translation. -/
theorem interfaceRegroupedComponents_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (S : Finset (InterfaceAtomOf M)) :
    interfacePerturbedRegroupedComponents (S.map ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩)
      (interfaceWitnessEnlargement U β M') =
    (interfacePerturbedRegroupedComponents S (interfaceWitnessEnlargement U β M)).map
      (Finset.mapEmbedding (Finset.mapEmbedding
        ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding).toEmbedding := by
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' := ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  unfold interfacePerturbedRegroupedComponents
  rw [interfacePerturbedExpandedComponents_translate u hφ S]
  apply interfacePerturbedMixedComponents_map_of_overlap
  intro B _ C _
  change Disjoint (interfaceWitnessEnlargement U β M' (B.map e))
    (interfaceWitnessEnlargement U β M' (C.map e)) ↔ _
  rw [interfaceWitnessEnlargement_translate U β M M' u hφ B,
    interfaceWitnessEnlargement_translate U β M M' u hφ C]
  exact Finset.disjoint_map _

/-- The complete collection of observed groups translates with the history. -/
theorem interfaceCompleteObservation_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (X : InterfaceHistoryOf M) :
    interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M') (fun _ => True)
      (interfaceTranslateHistory u hφ X) =
    (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M) (fun _ => True) X).map
      (Finset.mapEmbedding (Finset.mapEmbedding
        ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding).toEmbedding := by
  simp only [interfacePerturbedCompleteObservation, Finset.filter_true]
  change interfacePerturbedRegroupedComponents (interfaceBudgetDecomposeGroups (interfaceTranslateHistory u hφ X)) _ =
    (interfacePerturbedRegroupedComponents (interfaceBudgetDecomposeGroups X) _).map _
  rw [interfaceBudgetDecomposeGroups_translate]
  simpa [Finset.map_eq_image] using interfaceRegroupedComponents_translate U β u hφ
    (interfaceBudgetDecomposeGroups X)

end
end TiltedIsing.Impl.Transfer
