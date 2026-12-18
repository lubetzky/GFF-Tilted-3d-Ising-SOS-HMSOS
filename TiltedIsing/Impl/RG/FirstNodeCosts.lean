-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodePatchForms
import Mathlib.Tactic

/-! # Node envelopes for actual external kernels and patch Gram vectors

Infrastructure for Step 3 of the proof of Proposition 5.12 [`st:first-node`]. Coefficient and geometric assumptions
are kept in helpers with distinct names until the source-node assembly.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The fat-node envelope before replacing actual occurrence norms by
uniform bounds. It contains the actual selected-patch determinant and
the actual external convolutions. Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
noncomputable def firstNodePatchEnvelope {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (coefficient : ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient/(selectedPatchMatrix S D.weights).det‖ *
    firstNodeCompletedEnvelope
      (fun _ => firstNodeWhiteExternalCost D.weights ζ d a c)
      (fun i => ‖W (selectedPatchFourierCoord (-S.white i))‖)
      (firstNodeBlackExternalCost S D.weights ζ d a c)
      (fun i => ‖B (firstNodePatchForm S D.weights i)‖)

/-- Analytic bounds for all actual occurrence choices, uniform in the
selected patch and in `u,d`. Only the exceptional subset pays `A`.
The source's `C_{u,d,c}` can be taken to be the explicit `A` below. -/
theorem firstNodePatchEnvelope_le_of_gram_and_gain
    (D : FirstIntegrationCutoff) {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧
      ∀ Cg u : ℝ, 0 < Cg → 0 < u →
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace)
        (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D Cg u W B →
      ∀ d a : ℝ, 0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 → a < c₀*Real.sqrt d/2 →
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient : ℂ),
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) →
      ‖coefficient‖ ≤ Real.exp (ε*(2*n)) →
      Real.exp ((P-η)*n) ≤ ‖(selectedPatchMatrix S D.weights).det‖ →
      firstNodePatchEnvelope S D ζ d a c coefficient W B ≤
        Real.exp ((-(P-η)/2+ε+(u^2/2+C*Real.sqrt d)+
          η*Real.log (1+Cg/u+C/Real.sqrt d))*(2*n)) := by
  obtain ⟨Ce,c₀,hCe,hc₀,hcost⟩ := firstBalanceExternalCosts D.weights hζ hs hp
  refine ⟨c*Ce,c₀,mul_nonneg hc hCe.le,hc₀,?_⟩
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
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u (c*Ce) d
    (1+Cg/u+(c*Ce)/Real.sqrt d) coefficient (selectedPatchMatrix S D.weights).det
    (mul_nonneg hc hCe.le) (by
      have hg : 0 ≤ Cg/u := (div_pos hCg hu).le
      have he : 0 ≤ (c*Ce)/Real.sqrt d := by positivity
      linarith)
  · intro i
    linarith [hgram.2.1 (selectedPatchFourierCoord (-S.white i))]
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := firstNodePatchForm_gram_bound S D Cg u W B hgram i
    rw [if_pos hI] at hg
    linarith [hblackInterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg := firstNodePatchForm_gram_bound S D Cg u W B hgram i
    rw [if_neg hI] at hg
    linarith [hblackCost i]
  · simpa [hcard] using hcount
  · exact hcoeff
  · exact hdet

end TiltedIsing.Impl.RG
