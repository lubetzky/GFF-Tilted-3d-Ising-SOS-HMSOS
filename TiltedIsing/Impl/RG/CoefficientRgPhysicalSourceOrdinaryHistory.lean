-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.CoefficientRgShellControlDischarge
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import Mathlib.Tactic

/-! # The ordinary prescribed history at the physical marked step -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The local part inserted into the actual ordinary source-free input is
uniformly of order (d_\beta) along the causal history. The constant
quadratic term is in the outer chart's units and the other jets are
unchanged by the chart change (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceLocalMagnitude_le_of_uniformBounds
    {D : AdaptedInfraredCutoffData} {κ ρ C r : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hf : O.FlowIsCausal) (h : O.UniformBounds C r) (hr : 0 < r) (j : ℕ) :
    ((O.prescribedHistory.localCoefficients j).magnitude : ℝ) ≤ 2 * (C * O.dBeta) := by
  have hC : 0 ≤ C * O.dBeta := (abs_nonneg _).trans h.2.2.1
  have hqsum := h.2.1 j
  have hdecay : ((2 : ℝ) ^ (-r)) ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)).le
  have hj := hqsum.trans (mul_le_of_le_one_right hC hdecay)
  have hq₀ : 0 ≤ criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) :=
    (norm_nonneg _).trans (le_max_left _ _)
  have hq : criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) ≤ C * O.dBeta := by
    linarith [abs_nonneg (O.flow.history.lambda (j + 1) - O.flow.history.lambda j),
      abs_nonneg (O.flow.history.lambda j - O.flow.lambdaLimit)]
  have hlambda : |O.flow.history.lambda j| ≤ 2 * (C * O.dBeta) := calc
    _ ≤ |O.flow.history.lambda j - O.flow.lambdaLimit| + |O.flow.lambdaLimit| := by
      simpa only [sub_add_cancel] using
        (abs_add_le (O.flow.history.lambda j - O.flow.lambdaLimit) O.flow.lambdaLimit)
    _ ≤ _ := by
      linarith [h.2.2.1, abs_nonneg (O.flow.history.lambda (j + 1) - O.flow.history.lambda j)]
  obtain ⟨t, x, -, -, -, he, -, -, -, hprescribed, -⟩ := hf
  rw [hprescribed, ← he]
  apply JetLocalCoefficients.magnitude_le_of_coefficients_le _ _ (by positivity)
  · intro w
    change ‖(O.flow.history.q j).1 w / (2 : ℂ)‖ ≤ _
    have hw := (norm_le_pi_norm (O.flow.history.q j).1 w).trans
      ((le_max_left _ _).trans hq)
    rw [norm_div, Complex.norm_ofNat]
    linarith
  · intro w a
    change ‖(O.flow.history.q j).2 (w, a)‖ ≤ _
    exact (norm_le_pi_norm (O.flow.history.q j).2 (w, a)).trans
      ((le_max_right _ _).trans (hq.trans (by linarith)))
  · change ‖(O.flow.history.lambda j : ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hlambda

/-- The localized ordinary input has a finite norm of order \(d_\beta\)
at the same spatial and degree weights as the marked estimate. This is the
local part of the ordinary endpoint bound (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceLocalKernel_normAt_le_of_uniformBounds
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C r : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hf : O.FlowIsCausal) (h : O.UniformBounds C r) (hr : 0 < r)
    (κ ρ : ℝ) (j : ℕ) :
    let s := infraredScale D.shell j
    (JetKernel.localize D.shell.p s (O.prescribedHistory.localCoefficients j)).normAt κ ρ s ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * (2 * (C * O.dBeta))) := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine (JetKernel.localize_normAt_le D.shell.p κ ρ s hs _).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (O.sourceLocalMagnitude_le_of_uniformBounds hf h hr j) (by positivity))

/-- On each fixed adapted chart, the bounded coefficients and causal
normalization discharge every field of the ordinary prescribed-history
bound at the actual shell multipliers. The same constants apply at every
root scale and at any smaller positive spatial exponent
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_sourceRGHistoryBounds_of_uniformBounds
    (D : AdaptedInfraredCutoffData) :
    ∃ ε₁ κ₀ : ℝ, 0 < ε₁ ∧ 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ c₁ cΓ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧
        ∀ {κFlow ρ C r ε : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
          O.FlowIsCausal → O.UniformBounds C r → 0 < r →
          max (2 * (C * O.dBeta)) (C * O.dBeta ^ 2) ≤ ε → ε ≤ ε₁ →
          ∀ j, SourceRGHistoryBounds D κ c₁ cΓ ε j O.normalizedShells O.prescribedHistory := by
  obtain ⟨ε₁, κ₀, hε₁, hκ₀, hhist⟩ := criticalCausalShells_sourceRGHistoryBounds_le D
  refine ⟨ε₁, κ₀, hε₁, hκ₀, ?_⟩
  intro κ hκ hκle
  obtain ⟨c₁, cΓ, hc₁, hcΓ, hb⟩ := hhist κ hκ hκle
  refine ⟨c₁, cΓ, hc₁, hcΓ, ?_⟩
  intro κFlow ρ C r ε O hf hB hr hs hε j
  let Dh := criticalHalfCutoff D
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  have hNorm := O.hasCausalNormalization_of_flowIsCausal hf hB
  have hζ (k : ℕ) : |R.z (k + 1)| ≤ ε := by
    rw [← hNorm.ratio_eq_scalarJet k]
    exact (hB.2.2.2 k).trans ((le_max_right _ _).trans hs)
  have hlocal (k : ℕ) : ‖jetFlowLocalEncode (O.prescribedHistory.localCoefficients k)‖ ≤ ε :=
    (jetFlowLocalEncode_norm_le_magnitude _).trans
      ((O.sourceLocalMagnitude_le_of_uniformBounds hf hB hr k).trans ((le_max_left _ _).trans hs))
  have hg : O.normalizedShells = criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false := by
    obtain ⟨t, x, -, -, -, he, -, -, heq, -, -⟩ := hf
    dsimp only [R]
    rw [he]
    exact heq
  rw [hg]
  exact hb ε hε R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) false
    O.prescribedHistory j (O.prescribedNormalization_eq_of_flowIsCausal hf)
    (fun k _ => hlocal k) (fun k _ => hζ k)

/-! ## Statement

The local jets and normalized shells are those of the matched carrier.
The supplied ratio and coefficient bounds have the common matched-flow
constant. The analytic shell constants are fixed at the chart before the
flow and root scale. The conclusion supplies the history input for the
ordinary source tree theorem. The initial endpoint norm and the norm of
the ordinary remainder representative are separate proof obligations.
-/

end TiltedIsing.Impl.RG
