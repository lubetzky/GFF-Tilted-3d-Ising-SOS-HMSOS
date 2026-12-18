-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledHistoryBound
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedGram
import Mathlib.Tactic

/-! # Common spatial exponent for the centered contraction and sampling -/

public section

namespace TiltedIsing.Impl.RG

/-- The causal shell estimates hold at a common fixed exponent below a prescribed
positive cap, such as the exponent admitted by the retained sampling estimate.
The Gram, displacement, and selected-row bounds use the same pairing
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_rescaledCenteredShell_of_causal_of_cap
    (D : AdaptedInfraredCutoffData) {κCap : ℝ} (hCap : 0 < κCap) :
    ∃ ε κ c₁ cΓ C : ℝ, 0 < ε ∧ 0 < κ ∧ κ ≤ κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ {κFlow ρ K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
        ∀ j,
          let s := infraredScale D.shell j
          let g := sourceRGPairing D O.normalizedShells j
          ∃ S : JetKernelTreeShellControl g κ s c₁ cΓ,
            S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * s) ∧
              ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
                (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
                (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
                (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
                (v : {v : Fin (r + 1) // v ≠ root}) (black : Bool) (u : ℤ × ℤ),
                let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
                let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
                  (endpoints t) black u
                Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨εG, κG, c₁, cΓ, hεG, hκG, hc₁, hcΓ, hG⟩ :=
    matchedBulkFlow_treeControlWithDisplacement_of_causal D
  obtain ⟨εA, C, c, hεA, hC, hc, hA⟩ := matchedBulkFlow_rescaledParentAxisRow_of_causal D
  let κ := min κG (min (c / 2) κCap)
  have hκ : 0 < κ := lt_min hκG (lt_min (by positivity) hCap)
  have hκG' : κ ≤ κG := min_le_left _ _
  have hκc : κ ≤ c / 2 := (min_le_right κG _).trans (min_le_left _ _)
  have hκCap : κ ≤ κCap := (min_le_right κG _).trans (min_le_right _ _)
  refine ⟨min εG εA, κ, c₁, cΓ, C, lt_min hεG hεA, hκ, hκCap, hc₁, hcΓ, hC, ?_⟩
  intro κFlow ρ K O hflow hnorm hsmall j s g
  obtain ⟨S, hD⟩ := hG O hflow hnorm (hsmall.trans (min_le_left _ _)) j
  refine ⟨S.shrinkSpatialExponent hκ.le hκG',
    S.hasDisplacementBound_shrinkSpatialExponent hκ.le hκG' hD, ?_⟩
  intro r q n a h root pivot y v black u endpoints row
  exact hA O hflow hnorm (hsmall.trans (min_le_right _ _)) j
    (κ := κ) hκc a h root pivot y v black u

end TiltedIsing.Impl.RG
