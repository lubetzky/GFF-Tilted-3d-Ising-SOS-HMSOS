-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdColumns

/-! # Translation of group records -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The third-stage column entry of a relative group record is invariant under translation. -/
theorem interfaceGroupDatum_thirdStage_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) :
    (interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u)).thirdStageColumns =
      (interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x).thirdStageColumns := by
  change (if h : (interfaceGroupThirdStageSet _ _ _).Finite then h.toFinset else ∅) =
    (if h : (interfaceGroupThirdStageSet _ _ _).Finite then h.toFinset else ∅)
  rw [interfaceGroupThirdStageSet_translate U β u hφ G x]

/-- All entries of a relative group record are invariant under translation. -/
theorem interfaceGroupDatum_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) :
    interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u) = interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x := by
  cases h₁ : interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u) with
  | mk p₁ f₁ s₁ t₁ e₁ =>
    cases h₂ : interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x with
    | mk p₂ f₂ s₂ t₂ e₂ =>
      have hp := interfaceGroupDatum_pattern_translate U β u hφ G x
      have hf := interfaceGroupDatum_firstStage_translate U β u hφ G x
      have hs := interfaceGroupDatum_secondStage_translate U β u hφ G x
      have ht := interfaceGroupDatum_thirdStage_translate U β u hφ G x
      have he := interfaceGroupDatum_excess_translate U β u hφ G x
      rw [h₁, h₂] at hp hf hs ht he
      cases hp; cases hf; cases hs; cases ht; cases he; rfl

/-- A group meets a site exactly when its translate meets the translated site. -/
theorem interfaceGroupMeets_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) :
    InterfaceGroupMeets (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u) ↔ InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x := by
  unfold InterfaceGroupMeets
  rw [interfaceGroupTriangles_translate U β u hφ G, blackVertex_add_eq_translateHex]
  exact translateHex_mem_planarPreimage_iff _ _ _

/-- A group is planar at a site exactly when its translate is planar at the translated site. -/
theorem interfaceGroupPlanarAt_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) :
    PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding))
      (x + diagProj u) ↔
    PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) x := by
  rw [interfaceGroupTriangles_translate U β u hφ G]
  exact planarAt_qHexTranslate _ _ _

end
end TiltedIsing.Impl.Transfer
