-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyThin
public import TiltedIsing.Impl.RG.FirstTreesChoiceEnvelope
import Mathlib.Tactic

/-! # Family-uniform fat-node occurrence bounds

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The left side uses the actual
patch determinant, actual external kernels, and actual Gram norms.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Actual independently padded family patch envelope (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]).
Only retained integrated costs are padded; the original determinant is retained. -/
noncomputable def firstStepFamilyPaddedPatchEnvelope {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) {n t : ℕ} (S : SelectedPatchSupport n t)
    (c : ℝ) (coefficient : ℂ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient / (selectedPatchMatrix S D.weights).det‖ *
    firstTreePaddedChoiceEnvelope (fun _ => firstStepFamilyWhiteCost D member c)
      (fun i => ‖W (selectedPatchFourierCoord (-S.white i))‖)
      (firstStepFamilyBlackCost D member S c)
      (fun i => ‖B (firstNodePatchForm S D.weights i)‖)

/-- Generalized numerical occurrence estimate. The three premises on a
patch are the geometric/coefficient inputs, discharged later by canonical
packing, rather than new hypotheses on a source node. -/
theorem firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient : ℂ)
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε*(2*n)))
    (hdet : Real.exp ((P-η)*n) ≤ ‖(selectedPatchMatrix S D.weights).det‖) :
    firstStepFamilyPaddedPatchEnvelope D member S c coefficient W B ≤
      Real.exp ((-(P-η)/2+ε+(u^2/2+firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale)+
        η*Real.log (1+(3*C.ordinaryMass)/u+
          firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale))*(2*n)) := by
  let d := C.scale
  let E₀ := firstStepFamilyExternalCostConstant C c
  have hmass := C.ordinaryMass_pos
  have hext := C.externalMass_pos
  have hCg : 0 < 3*C.ordinaryMass := by positivity
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀, firstStepFamilyExternalCostConstant]; positivity
  obtain ⟨hwhite,hblack⟩ := firstStepFamily_externalPatchCosts D member
  let E := Finset.univ.filter (fun i => ¬ S.IsWhiteInterior i)
  have hE (i : Fin n) : i ∈ E ↔ ¬ S.IsWhiteInterior i := by simp [E]
  have hcard : E.card = Fintype.card S.dual.Residual := by
    simp [E, SelectedPatchSupport.Residual, SelectedPatchSupport.IsWhiteInterior,
      Fintype.card_subtype]
    rfl
  have hwhiteCost : firstStepFamilyWhiteCost D member c ≤ E₀*Real.sqrt d := by
    unfold firstStepFamilyWhiteCost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwhite hc) (Real.sqrt_nonneg d)
  have hblackCost (i : Fin n) : firstStepFamilyBlackCost D member S c i ≤ E₀/Real.sqrt d := by
    unfold firstStepFamilyBlackCost
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hblack n t S i).1) hc) (Real.sqrt_nonneg d)
  have hblackInterior (i : Fin n) (hi : S.IsWhiteInterior i) :
      firstStepFamilyBlackCost D member S c i ≤ E₀*Real.sqrt d := by
    unfold firstStepFamilyBlackCost
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hblack n t S i).2 hi) hc) (Real.sqrt_nonneg d)
    have hd' := Real.sq_sqrt C.scale_pos.le
    have hs' := Real.sqrt_pos.mpr C.scale_pos
    apply h.trans_eq
    dsimp only [d, E₀, firstStepFamilyExternalCostConstant]
    field_simp
    nlinarith
  apply firstNode_fat_envelope_le_of_costs E _ _ _ _ P η ε u E₀ d
    (1+(3*C.ordinaryMass)/u+E₀/Real.sqrt d) coefficient (selectedPatchMatrix S D.weights).det
    hE₀ (by
      have hg : 0 ≤ (3*C.ordinaryMass)/u := (div_pos hCg hu).le
      have he : 0 ≤ E₀/Real.sqrt d := by positivity
      linarith)
  · intro i
    unfold firstStepFamilyWhiteCost firstIntegrationExternalWeightedL1
    exact mul_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg _)
  · intro i
    positivity
  · intro i
    unfold firstStepFamilyBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg _)
  · intro i
    positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hg := max_le hsqrt (hgram.2.1 (selectedPatchFourierCoord (-S.white i)))
    linarith [hwhiteCost]
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := firstStepFamily_patchGram D member u W B hgram S i
    rw [if_pos hI] at hg
    have hpadded : max 1 ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1 := max_le le_rfl hg
    linarith [hblackInterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg := firstStepFamily_patchGram D member u W B hgram S i
    rw [if_neg hI] at hg
    have hgp : 0 ≤ (3*C.ordinaryMass)/u := (div_pos hCg hu).le
    have hpadded : max 1 ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1+(3*C.ordinaryMass)/u :=
      max_le (by linarith) (by linarith)
    linarith [hblackCost i]
  · simpa [hcard] using hcount
  · exact hcoeff
  · exact hdet

end TiltedIsing.Impl.RG

