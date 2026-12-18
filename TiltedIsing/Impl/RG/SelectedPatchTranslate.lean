-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropyResidual
import Mathlib.Tactic

/-! # Translation of the actual selected-patch matrices

The patches used in the proof of Proposition 5.5 [`prop:fat_pattern`] are translates of one selected
entropy region. Translation preserves their literal Kasteleyn matrices,
interior rows, residual count, and determinant gain.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Translate every physical coordinate without changing patch labels or
the arbitrary complement pairing (the proof of Proposition 5.5 [`prop:fat_pattern`]). -/
@[expose] def SelectedPatchSupport.translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) : SelectedPatchSupport n t where
  black i := S.black i + a
  white i := S.white i + a
  black_injective := fun _ _ h => S.black_injective (add_right_cancel h)
  white_injective := fun _ _ h => S.white_injective (add_right_cancel h)
  patch := S.patch

theorem selectedPatch_edgeWeight_translate (w : LiquidHoneycombWeights)
    (x y a : HexCoord) : planeEdgeWeight w (x+a) (y+a) = planeEdgeWeight w x y := by
  have h₀ : y+a = x+a-(0,1) ↔ y = x-(0,1) := by
    constructor <;> intro h <;> apply Prod.ext <;>
      have h₁ := congrArg Prod.fst h <;> have h₂ := congrArg Prod.snd h <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at * <;> omega
  have h₁ : y+a = x+a+(1,0) ↔ y = x+(1,0) := by
    constructor <;> intro h <;> apply Prod.ext <;>
      have h₁ := congrArg Prod.fst h <;> have h₂ := congrArg Prod.snd h <;>
      simp only [Prod.fst_add, Prod.snd_add] at * <;> omega
  simp only [planeEdgeWeight, h₀, h₁, add_left_inj]

theorem selectedPatch_neighbor_translate (x a : HexCoord) (r : Fin 3) :
    honeycombNeighborCoord (x+a) r = honeycombNeighborCoord x r + a := by
  fin_cases r <;> simp [honeycombNeighborCoord] <;> abel

theorem selectedPatchMatrix_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (a : HexCoord) :
    selectedPatchMatrix (S.translate a) w = selectedPatchMatrix S w := by
  ext i j
  simp [selectedPatchMatrix, SelectedPatchSupport.translate, selectedPatch_edgeWeight_translate]

theorem selectedPatch_isInterior_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) (i : Fin n) :
    (S.translate a).IsInterior i ↔ S.IsInterior i := by
  simp only [SelectedPatchSupport.IsInterior, SelectedPatchSupport.translate,
    selectedPatch_neighbor_translate, add_left_inj]

theorem selectedPatch_residual_card_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) :
    Fintype.card (S.translate a).Residual = Fintype.card S.Residual := by
  exact Fintype.card_congr (Equiv.subtypeEquivRight
    (fun i => not_congr (selectedPatch_isInterior_translate S a i)))

/-- The geometric `8L` loss remains valid for every translated entropy
patch, before any global coverage estimate is used. -/
theorem selectedPatchSupportOfEntropy_translate_residual_card_le (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (a : HexCoord) :
    Fintype.card ((selectedPatchSupportOfEntropy L T).translate a).Residual ≤ 8*L := by
  rw [selectedPatch_residual_card_translate]
  exact selectedPatchSupportOfEntropy_residual_card_le L T

/-- The same actual selected region works in every translated square;
the threshold precedes the liquid weights, as in the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
theorem selectedPatchSupportOfEntropy_translated_gain_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching, ∀ a : HexCoord,
        Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤
          ‖(selectedPatchMatrix ((selectedPatchSupportOfEntropy L T).translate a) w).det‖ := by
  obtain ⟨L₀,hL₀⟩ := selectedPatchSupportOfEntropy_gain_of_externalInputs hexistence hpressure δ hδ
  refine ⟨L₀,fun L hL w => ?_⟩
  obtain ⟨T,hT⟩ := hL₀ L hL w
  exact ⟨T,fun a => by simpa only [selectedPatchMatrix_translate] using hT⟩

end TiltedIsing.Impl.RG
