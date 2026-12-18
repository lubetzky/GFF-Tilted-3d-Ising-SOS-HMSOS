-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
import Mathlib.Tactic

/-! # Family-uniform fat-node occurrence bounds

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The left side uses the actual
patch determinant, actual external kernels, and actual Gram norms.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Actual balanced white external cost. -/
noncomputable def firstStepFamilyWhiteCost {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (c : ℝ) : ℝ :=
  c * firstIntegrationExternalWeightedL1 C.externalExponent (D.externalKernel member) *
    Real.sqrt C.scale

/-- Actual balanced black external cost of a selected patch column. -/
noncomputable def firstStepFamilyBlackCost {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) {n t : ℕ} (S : SelectedPatchSupport n t)
    (c : ℝ) (i : Fin n) : ℝ :=
  c * firstIntegrationExternalWeightedL1 C.externalExponent
    (firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i) / Real.sqrt C.scale

/-- Actual completed fat-node envelope, retaining the original Kasteleyn
determinant. No bound is substituted into this definition. -/
noncomputable def firstStepFamilyPatchEnvelope {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) {n t : ℕ} (S : SelectedPatchSupport n t)
    (c : ℝ) (coefficient : ℂ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient / (selectedPatchMatrix S D.weights).det‖ *
    firstNodeCompletedEnvelope (fun _ => firstStepFamilyWhiteCost D member c)
      (fun i => ‖W (selectedPatchFourierCoord (-S.white i))‖)
      (firstStepFamilyBlackCost D member S c)
      (fun i => ‖B (firstNodePatchForm S D.weights i)‖)

/-- The explicit exterior cost constant depends only on numerical class
data and the fixed degree weight. -/
noncomputable def firstStepFamilyExternalCostConstant (C : FirstStepFamilyConstants) (c : ℝ) : ℝ :=
  c * (3 * Real.exp C.externalExponent * C.externalMass)

/-- Generalized numerical occurrence estimate. The three premises on a
patch are the geometric/coefficient inputs, discharged later by canonical
packing, rather than new hypotheses on a source node. -/
theorem firstStepFamilyPatchEnvelope_le_of_gram_and_gain
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient : ℂ)
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε*(2*n)))
    (hdet : Real.exp ((P-η)*n) ≤ ‖(selectedPatchMatrix S D.weights).det‖) :
    firstStepFamilyPatchEnvelope D member S c coefficient W B ≤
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
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u E₀ d
    (1+(3*C.ordinaryMass)/u+E₀/Real.sqrt d) coefficient (selectedPatchMatrix S D.weights).det
    hE₀ (by
      have hg : 0 ≤ (3*C.ordinaryMass)/u := (div_pos hCg hu).le
      have he : 0 ≤ E₀/Real.sqrt d := by positivity
      linarith)
  · intro i
    linarith [hgram.2.1 (selectedPatchFourierCoord (-S.white i))]
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := firstStepFamily_patchGram D member u W B hgram S i
    rw [if_pos hI] at hg
    linarith [hblackInterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg := firstStepFamily_patchGram D member u W B hgram S i
    rw [if_neg hI] at hg
    linarith [hblackCost i]
  · simpa [hcard] using hcount
  · exact hcoeff
  · exact hdet

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamilyPatchEnvelope_le_of_gram_and_gain`

Verbatim Lean statement:

```lean
theorem firstStepFamilyPatchEnvelope_le_of_gram_and_gain
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient : ℂ)
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε*(2*n)))
    (hdet : Real.exp ((P-η)*n) ≤ ‖(selectedPatchMatrix S D.weights).det‖) :
    firstStepFamilyPatchEnvelope D member S c coefficient W B ≤
      Real.exp ((-(P-η)/2+ε+(u^2/2+firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale)+
        η*Real.log (1+(3*C.ordinaryMass)/u+
          firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale))*(2*n))
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
* The coefficient / geometric inequalities are helper premises, to be discharged
  when the canonical input is inserted; they are not added to a source statement.
-/
