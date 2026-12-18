-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGridCopies
public import TiltedIsing.Impl.RG.SelectedPatchFill
import Mathlib.Tactic

/-! # The actual global patch matrix, before the fat-coverage estimate

See the proof of Proposition 5.5 [`prop:fat_pattern`]; §5.3 [`sec:first-integration`]. Every balanced finite physical
support is filled by translated selected entropy regions and an actual
identity complement. The conclusion keeps the exact uncovered-grid
deficit, so no geometric coverage assertion is used as a premise.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Both color classes of a finite support, in the fundamental-cell
coordinates of Lemma 5.4 [`lem:fat-coverage`]. -/
@[expose] def selectedPatchAmbientVertices (B W : Finset HexCoord) : Finset HexVertex :=
  (B.product {true}) ∪ (W.product {false})

/-- Global matrix construction with its literal determinant gain and
residual deficit. This is a conditional-input assembly helper, not a
replacement for the still-needed fat-coverage estimate. The only
external premises are the two entropy-patch inputs. -/
theorem selectedPatchGlobalAssembly_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, L₀ ≤ L → ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching, ∀ (o : HexCoord) (B W : Finset HexCoord),
        B.card = W.card →
        let Q := selectedPatchCompleteGrid L o (selectedPatchAmbientVertices B W)
        ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
          n = B.card ∧ t = Q.card ∧
          Set.range S.black = (B : Set HexCoord) ∧
          Set.range S.white = (W : Set HexCoord) ∧
          Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2*Q.card) ≤
            ‖(selectedPatchMatrix S w).det‖ ∧
          (Fintype.card S.Residual : ℝ) ≤
            B.card - (L : ℝ)^2*Q.card + 16*(L : ℝ)*Q.card := by
  obtain ⟨L₀,hL₀⟩ := selectedPatchSupportOfEntropy_gain_of_externalInputs
    hexistence hpressure δ hδ
  refine ⟨L₀,?_⟩
  intro L hL w
  obtain ⟨T,hgain⟩ := hL₀ L hL w
  refine ⟨T,?_⟩
  intro o B W hBW
  let V := selectedPatchAmbientVertices B W
  let Q := selectedPatchCompleteGrid L o V
  let P := selectedPatchSupportOnGrid L o Q T
  have hsub : Q.biUnion (selectedPatchGridSquare L o) ⊆ V :=
    selectedPatchRetainedGrid_subset L o V (selectedPatchGridCandidates L o V)
  have hB : ∀ i, P.black i ∈ B := by
    intro i
    have h := hsub (selectedPatchSupportOnGrid_black_mem L o Q T i)
    simpa [V,selectedPatchAmbientVertices,blackVertex] using h
  have hW : ∀ i, P.white i ∈ W := by
    intro i
    have h := hsub (selectedPatchSupportOnGrid_white_mem L o Q T i)
    simpa [V,selectedPatchAmbientVertices,whiteVertex] using h
  let S := P.fill B W hBW hB hW
  have hEst := selectedPatchSupportOnGrid_estimate_of_gain L o Q T w δ hgain
  refine ⟨_,_,S,selectedPatch_fill_size P B hB,by simp [Fintype.card_coe,Q,V],
    selectedPatch_fill_black_range P B W hBW hB hW,
    selectedPatch_fill_white_range P B W hBW hB hW,?_,?_⟩
  · simpa only [S,selectedPatch_fill_det] using hEst.1
  · have hr := (selectedPatch_fill_residual_card_le P B W hBW hB hW).trans
      (Nat.add_le_add_right hEst.2 _)
    have hr' : (Fintype.card S.Residual : ℝ) ≤
        8*(L : ℝ)*Q.card + (B \ Finset.univ.image P.black).card := by exact_mod_cast hr
    have hs : (entropyInteriorSize L T : ℝ)*Q.card +
        (B \ Finset.univ.image P.black).card = B.card := by
      have hs := selectedPatch_fill_size P B hB
      simpa only [Fintype.card_coe,Nat.cast_add,Nat.cast_mul] using
        congrArg (fun z : ℕ => (z : ℝ)) hs
    have hl : (L : ℝ)^2-8*(L : ℝ) ≤ entropyInteriorSize L T :=
      selectedPatchInterior_color_count L T true
    have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card)
    nlinarith

end TiltedIsing.Impl.RG
