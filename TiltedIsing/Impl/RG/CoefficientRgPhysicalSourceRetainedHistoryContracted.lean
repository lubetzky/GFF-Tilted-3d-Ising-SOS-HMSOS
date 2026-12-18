-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOccurrenceCentering
import Mathlib.Tactic

/-! # Connecting the contracted difference to the centered-history budget -/

public section

namespace TiltedIsing.Impl.RG

/-- The phase-free contracted difference in the one-retained case uses
exactly the arrays of the black-then-white centered history estimate.
The contracted mark can have either color. The absent block update is
represented by the actual `none` value of `sourceRGOccurrenceInBlock`
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredBlocks_eq_singleMove
    {q n : ℕ} (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (b w : Fin (q + q + n)) (i : Fin q) (slot : Fin n) (source : ℤ × ℤ) :
    let B := sourceBlackBlock q n
    let W := sourceWhiteBlock q n
    let R := sourceRetainedBlock q n slot
    let black := sourceShellHistoryMoveSite (z ∘ B) (sourceRGOccurrenceInBlock B b) source
    let white := sourceShellHistoryMoveSite (z ∘ W) (sourceRGOccurrenceInBlock W w) source
    let sameBlocks (contracted : Fin (q + q + n)) :=
      let z₁ := Function.update z contracted ((z contracted).1, source)
      black = z₁ ∘ B ∧ white = z₁ ∘ W
    ((b = B i ∧ w = R) → sameBlocks (B i)) ∧
      ((b = R ∧ w = W i) → sameBlocks (W i)) := by
  intro B W R black white sameBlocks
  have hB (j : Fin q) : (B j).val = j.val := rfl
  have hW (j : Fin q) : (W j).val = q + j.val := rfl
  have hR : R.val = q + q + slot.val := rfl
  have hnone (e : Fin q ↪ Fin (q + q + n)) {v : Fin (q + q + n)}
      (h : ∀ j, e j ≠ v) : sourceRGOccurrenceInBlock e v = none := by
    rw [sourceRGOccurrenceInBlock, dite_eq_right (fun ⟨j, hj⟩ => h j hj)]
  have hBW (j k : Fin q) : B j ≠ W k := by
    intro h
    have hh := congrArg Fin.val h
    rw [hB j, hW k] at hh
    have := j.isLt
    omega
  have hBR (j : Fin q) : B j ≠ R := by
    intro h
    have hh := congrArg Fin.val h
    rw [hB j, hR] at hh
    have := j.isLt
    omega
  have hWR (j : Fin q) : W j ≠ R := by
    intro h
    have hh := congrArg Fin.val h
    rw [hW j, hR] at hh
    have := j.isLt
    omega
  constructor
  · rintro ⟨hb, hw⟩
    refine ⟨?_, ?_⟩
    · simpa only [black, hb] using (sourceRGMoveOccurrence_comp_block B z (B i) source).symm
    · have he := (sourceRGMoveOccurrence_comp_block W z (B i) source).symm
      simpa only [white, hw, hnone W hWR, hnone W (fun j => (hBW i j).symm)] using he
  · rintro ⟨hb, hw⟩
    refine ⟨?_, ?_⟩
    · have he := (sourceRGMoveOccurrence_comp_block B z (W i) source).symm
      simpa only [black, hb, hnone B hBR, hnone B (fun j => hBW j i)] using he
    · simpa only [white, hw] using (sourceRGMoveOccurrence_comp_block W z (W i) source).symm

end TiltedIsing.Impl.RG
