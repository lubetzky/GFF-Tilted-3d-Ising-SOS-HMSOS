-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeCosts
public import TiltedIsing.Impl.RG.FirstTreesChoiceEnvelope
public import TiltedIsing.Impl.RG.FirstNodeThin
import Mathlib.Tactic

/-! # Thin-node envelope for independently padded fast choices

Step 3 of the proof of Proposition 5.12 [`st:first-node`]. The coefficient is the labelled thin coefficient;
every field position is allowed, including repetitions.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The thin-node occurrence sum uses the original ordinary black
fields; in particular it has no patch determinant denominator. -/
noncomputable def firstTreePaddedThinEnvelope {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ)
    (coefficient : ℂ) (x y : Fin n → ℤ × ℤ)
    (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient‖ * firstTreePaddedChoiceEnvelope
    (fun _ => firstNodeWhiteExternalCost D.weights ζ d a c) (fun i => ‖W (y i)‖)
    (fun _ => firstNodeOrdinaryBlackCost D.weights ζ d a c)
    (fun i => ‖B (.ordinary (x i))‖)

/-- The labelled thin coefficients satisfy the claimed node envelope,
with all costs obtained from the actual external kernels and actual
cutoff Gram representation. This is the thin clause of Step 3 of the proof of Proposition 5.12 [`st:first-node`]. -/
theorem firstTreePaddedThinEnvelope_of_gram {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstIntegrationCutoff) (F : RGAdmissible Ξ)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) (c : ℝ) (hc : 0 ≤ c)
    (Cg u : ℝ) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a < c₀*Real.sqrt d/2 →
        ∀ β : ℝ, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
        ∃ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
          ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
          ∀ x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ,
          firstTreePaddedThinEnvelope D ζ d a c
            (((Q.planarThinPart P : ℝ) : ℂ)*
              ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e)
            x y W B ≤ (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨Ce,c₀,hCe,hc₀,hcost⟩ := firstBalanceExternalCosts D.weights hζ hs hp
  refine ⟨Ce,c₀,hCe,hc₀,?_⟩
  intro d hd hd₁
  let K := 1+Real.sqrt (1+u^2)+c*Ce*Real.sqrt d+Cg/u+c*Ce/Real.sqrt d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a ha ha₁ had β hβ ξ hξ
  obtain ⟨Q,hQ⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  refine ⟨Q,?_⟩
  intro twist htwist P x y
  obtain ⟨_,hwhite,_⟩ := hcost d a hd hd₁ ha ha₁ had
  have hWcost : firstNodeWhiteExternalCost D.weights ζ d a c ≤ c*Ce*Real.sqrt d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwhite hc) (Real.sqrt_nonneg d)
  have hBcost : firstNodeOrdinaryBlackCost D.weights ζ d a c ≤ c*Ce/Real.sqrt d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwhite hc) (Real.sqrt_nonneg d)
  have hBnonneg : 0 ≤ firstNodeOrdinaryBlackCost D.weights ζ d a c := by
    unfold firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg d)
  have hK₁ : 1 ≤ K := by
    have h₁ : 0 ≤ c*Ce*Real.sqrt d := by positivity
    have h₂ : 0 ≤ c*Ce/Real.sqrt d := by positivity
    have h₃ : 0 ≤ Cg/u := by positivity
    dsimp [K]
    linarith [Real.sqrt_nonneg (1+u^2)]
  apply firstNode_thin_envelope_le_of_costs _ _ _ _ K (rgFermionThinRate F β) _ hK.le
    (by unfold rgFermionThinRate; positivity)
  · intro i
    exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  · intro i
    positivity
  · intro i
    exact hBnonneg
  · intro i
    positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have h := max_le hsqrt (hgram.2.1 (y i))
    have h₁ : 0 ≤ Cg/u := by positivity
    have h₂ : 0 ≤ c*Ce/Real.sqrt d := by positivity
    dsimp [K]
    linarith
  · intro i
    have h := hgram.2.2 (.ordinary (x i))
    change ‖B (.ordinary (x i))‖ ≤ Cg/u at h
    have hgp : 0 ≤ Cg/u := by positivity
    have hpadded : max 1 ‖B (.ordinary (x i))‖ ≤ 1+Cg/u :=
      max_le (by linarith) (by linarith)
    have h₁ : 0 ≤ c*Ce*Real.sqrt d := by positivity
    have h₂ := Real.sqrt_nonneg (1+u^2)
    dsimp [K]
    linarith
  · simpa only [rgPlanarPatternSupportFinset_card] using (hQ D.weights twist htwist P).1

end TiltedIsing.Impl.RG
