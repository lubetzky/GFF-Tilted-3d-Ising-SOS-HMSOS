-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateAtomInverse

/-! # Two-sided translation of actual witnesses -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Actual interface-witness membership is invariant under physical translation. -/
theorem interfaceWitnessAt_translate_iff
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) (W : Finset (PeriodicTile n a b)) :
    InterfaceWitnessAt U β M' (B.map ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩)
      (periodicTileFinsetShift n a b (diagProj u) W) ↔ InterfaceWitnessAt U β M B W := by
  have hback : (interfaceReferenceSurface M).1 =
      physicalInterfaceCubeTranslate (-u) (interfaceReferenceSurface M').1 := by
    rw [hφ]
    funext c
    simp [physicalInterfaceCubeTranslate, Prod.sub_def]
  have hdiag : diagProj (-u) = -diagProj u := by
    rcases u with ⟨x, y, z⟩
    ext <;> simp [diagProj] <;> ring
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' :=
    ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  let eb : InterfaceAtomOf M' ↪ InterfaceAtomOf M :=
    ⟨interfaceAtomTr (-u) hback, interfaceAtomTr_injective (-u) hback⟩
  have hB : (B.map e).map eb = B := by
    ext G
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨H, hH, rfl⟩, he⟩
      change interfaceAtomTr (-u) hback (interfaceAtomTr u hφ H) = G at he
      rw [interfaceAtomTr_inverse u hφ hback H] at he
      simpa only [he] using hH
    · intro hG
      exact ⟨_, ⟨G, hG, rfl⟩, interfaceAtomTr_inverse u hφ hback G⟩
  constructor
  · intro hw
    have hh := interfaceWitnessAt_translate U β M' M (-u) hback
      (B.map e)
      (periodicTileFinsetShift n a b (diagProj u) W) hw
    change InterfaceWitnessAt U β M ((B.map e).map eb)
      (periodicTileFinsetShift n a b (diagProj (-u))
        (periodicTileFinsetShift n a b (diagProj u) W)) at hh
    rw [hB, hdiag, interfacePeriodicTileFinsetShift_neg] at hh
    exact hh
  · exact interfaceWitnessAt_translate U β M M' u hφ B W

/-- The actual witness enlargement is translation covariant. -/
theorem interfaceWitnessEnlargement_translate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) :
    interfaceWitnessEnlargement U β M' (B.map
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩) =
      (interfaceWitnessEnlargement U β M B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n a b) u).toEmbedding := by
  apply interfaceWitnessEnlargement_translate_of_witnessAt U β M M' u hφ B
  exact interfaceWitnessAt_translate_iff U β M M' u hφ B

end
end TiltedIsing.Impl.Transfer
