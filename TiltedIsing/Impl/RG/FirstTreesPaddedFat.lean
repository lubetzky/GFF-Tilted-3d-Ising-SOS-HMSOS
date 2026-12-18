-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeCosts
public import TiltedIsing.Impl.RG.FirstParametersGram
public import TiltedIsing.Impl.RG.FirstTreesChoiceEnvelope
import Mathlib.Tactic

/-! # The actual independently padded fat choice envelope

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Padding the retained integrated
Gram costs before summing slot choices has the same uniform numerical
bound: the ordinary upper Gram bounds are already at least one, and
the exceptional constant includes the extra one explicitly.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Actual coefficient and patch determinant times all independent
fast/external choices, with only the integrated costs padded by one. -/
noncomputable def firstTreePaddedPatchEnvelope {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (coefficient : ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient/(selectedPatchMatrix S D.weights).det‖ *
    firstTreePaddedChoiceEnvelope
      (fun _ => firstNodeWhiteExternalCost D.weights ζ d a c)
      (fun i => ‖W (selectedPatchFourierCoord (-S.white i))‖)
      (firstNodeBlackExternalCost S D.weights ζ d a c)
      (fun i => ‖B (firstNodePatchForm S D.weights i)‖)

/-- The actual padded fat choice envelope has the same source exponent,
uniformly in the cutoff supplied after choosing its radius. -/
theorem firstTree_uniformPaddedPatchEnvelope
    (w : LiquidHoneycombWeights) {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w →
      ∀ Cg u : ℝ, 0 < Cg → 0 < u →
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace)
        (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D Cg u W B →
      ∀ d a : ℝ, 0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 → a < c₀*Real.sqrt d/2 →
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient : ℂ),
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) →
      ‖coefficient‖ ≤ Real.exp (ε*(2*n)) →
      Real.exp ((P-η)*n) ≤ ‖(selectedPatchMatrix S D.weights).det‖ →
      firstTreePaddedPatchEnvelope S D ζ d a c coefficient W B ≤
        Real.exp ((-(P-η)/2+ε+(u^2/2+C*Real.sqrt d)+
          η*Real.log (1+Cg/u+C/Real.sqrt d))*(2*n)) := by
  obtain ⟨Ce,c₀,hCe,hc₀,hcost⟩ := firstBalanceExternalCosts w hζ hs hp
  refine ⟨c*Ce,c₀,mul_nonneg hc hCe.le,hc₀,?_⟩
  intro D hw
  subst w
  intro Cg u hCg hu W B hgram d a hd hd₁ ha ha₁ had n t S P η ε coefficient
    hcount hcoeff hdet
  obtain ⟨_,hwhite,hblack⟩ := hcost d a hd hd₁ ha ha₁ had
  specialize hblack n t S
  let E := Finset.univ.filter (fun i => ¬ S.IsWhiteInterior i)
  have hE (i : Fin n) : i ∈ E ↔ ¬ S.IsWhiteInterior i := by simp [E]
  have hcard : E.card = Fintype.card S.dual.Residual := by
    simp [E, SelectedPatchSupport.Residual, SelectedPatchSupport.IsWhiteInterior,
      Fintype.card_subtype]
    rfl
  have hwhiteCost : firstNodeWhiteExternalCost D.weights ζ d a c ≤
      (c*Ce)*Real.sqrt d := by
    unfold firstNodeWhiteExternalCost
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwhite hc) (Real.sqrt_nonneg d)
  have hblackCost (i : Fin n) : firstNodeBlackExternalCost S D.weights ζ d a c i ≤
      (c*Ce)/Real.sqrt d := by
    unfold firstNodeBlackExternalCost
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hblack i).2.1 hc) (Real.sqrt_nonneg d)
  have hblackInterior (i : Fin n) (hi : S.IsWhiteInterior i) :
      firstNodeBlackExternalCost S D.weights ζ d a c i ≤ (c*Ce)*Real.sqrt d := by
    unfold firstNodeBlackExternalCost
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hblack i).2.2 hi) hc) (Real.sqrt_nonneg d)
    have hd' := Real.sq_sqrt hd.le
    have hs' := Real.sqrt_pos.mpr hd
    apply h.trans_eq
    field_simp
    nlinarith
  apply firstNode_fat_envelope_le_of_costs E _ _ _ _ P η ε u (c*Ce) d
    (1+Cg/u+(c*Ce)/Real.sqrt d) coefficient (selectedPatchMatrix S D.weights).det
    (mul_nonneg hc hCe.le) (by
      have hg : 0 ≤ Cg/u := (div_pos hCg hu).le
      have he : 0 ≤ (c*Ce)/Real.sqrt d := by positivity
      linarith)
  · intro i
    exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  · intro i
    positivity
  · intro i
    exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hc i
  · intro i
    positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hg := max_le hsqrt (hgram.2.1 (selectedPatchFourierCoord (-S.white i)))
    linarith [hwhiteCost]
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := firstNodePatchForm_gram_bound S D Cg u W B hgram i
    rw [if_pos hI] at hg
    have hpadded : max 1 ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1 := max_le le_rfl hg
    linarith [hblackInterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg := firstNodePatchForm_gram_bound S D Cg u W B hgram i
    rw [if_neg hI] at hg
    have hgp : 0 ≤ Cg/u := (div_pos hCg hu).le
    have hpadded : max 1 ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1+Cg/u :=
      max_le (by linarith) (by linarith)
    linarith [hblackCost i]
  · simpa [hcard] using hcount
  · exact hcoeff
  · exact hdet

end TiltedIsing.Impl.RG
