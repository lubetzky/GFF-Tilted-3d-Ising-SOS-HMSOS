-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRegroup
public import TiltedIsing.Impl.Interface.InterfaceTranslateEnergy
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement

/-! # Translation of expanded component costs -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Translating all atoms translates their union of expanded faces. -/
theorem interfaceExpandedComponentPattern_translate
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) :
    let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' :=
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
    interfaceExpandedComponentPattern M' (B.map e) =
      (interfaceExpandedComponentPattern M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  dsimp only
  ext q
  simp only [interfaceExpandedComponentPattern, mixedFamilyPattern, Finset.mem_biUnion,
    Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hq⟩
    change q ∈ interfacePerturbedExpandedPattern (interfaceAtomTr u hφ a) at hq
    rw [interfacePerturbedExpandedPattern_translate] at hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨r, ⟨a, ha, hr⟩, rfl⟩
  · rintro ⟨r, ⟨a, ha, hr⟩, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    change _ ∈ interfacePerturbedExpandedPattern (interfaceAtomTr u hφ a)
    rw [interfacePerturbedExpandedPattern_translate]
    exact Finset.mem_map.mpr ⟨r, hr, rfl⟩

/-- Translating all atoms preserves their total allocated excess. -/
theorem interfaceExpandedComponentExcess_translate
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) :
    let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' :=
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
    interfaceExpandedComponentExcess M' (B.map e) = interfaceExpandedComponentExcess M B := by
  dsimp only [interfaceExpandedComponentExcess]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  exact interfaceProposedGroupEnergy_translate u hφ a

/-- The low-cost criterion is invariant under translation. -/
theorem interfaceExpandedComponentLowCost_translate
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂) (β : ℝ)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) :
    let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' :=
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
    InterfaceExpandedComponentLowCost β M' (B.map e) ↔ InterfaceExpandedComponentLowCost β M B := by
  dsimp only [InterfaceExpandedComponentLowCost]
  rw [interfaceExpandedComponentExcess_translate, interfaceExpandedComponentPattern_translate,
    Finset.card_map]

/-- Off the low-cost regime, the concrete witness enlargement translates. -/
theorem interfaceWitnessEnlargement_translate_of_not_lowCost
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) (h : ¬ InterfaceExpandedComponentLowCost β M B) :
    let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' :=
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
    interfaceWitnessEnlargement U β M' (B.map e) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  dsimp only
  have h' : ¬ InterfaceExpandedComponentLowCost β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) := by
    intro hc
    exact h ((interfaceExpandedComponentLowCost_translate M M' β u hφ B).mp hc)
  rw [interfaceWitnessEnlargement_of_not_lowCost U β M' _ h',
    interfaceWitnessEnlargement_of_not_lowCost U β M B h]
  exact interfaceExpandedComponentPattern_translate M M' u hφ B

end
end TiltedIsing.Impl.Transfer
