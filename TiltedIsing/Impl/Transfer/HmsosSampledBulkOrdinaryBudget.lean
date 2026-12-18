-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOrdinaryBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarFlow
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryHistory
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import Mathlib.Tactic

/-! # The ordinary input used by the physical sampled bulk source rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

/-- The causal history and the compensated initial trim give the
ordinary branching budget at every shell of the same matched member.
The degree weight of the calculus can be selected independently
of the weight indexing the matched output (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sampledBulkOrdinaryBudget_of_causal_and_initialTrim
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (B r : ℝ) (hB : 1 ≤ B) (hr : 0 < r) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ 4 * Real.sqrt C.cΓ ≤ C.ρ ∧
    ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.UniformBounds B r → O.dBeta ≤ η →
      (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (O.normalizedShells j)) →
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ O.initialInteraction D.shell 0).normAt
        C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * O.dBeta) →
      ∀ j,
        let s := infraredScale D.shell j
        let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
        V.FiniteAt C.κ C.ρ s ∧ (V.normAt C.κ C.ρ s).toReal ≤ K * O.dBeta ∧
          (C.c₁ / C.cΓ) * (V.normAt C.κ C.ρ s).toReal ≤ 1 / 4 := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨K, d, hK, hd, hDegree, hBudget⟩ :=
    sourceRGSampledSourceFreeInput_branchingBudget_of_sampledFlow C (2 * B) (by positivity)
  let η := min d (min 1 (C.ε₀ / (2 * B)))
  refine ⟨K, η, hK, lt_min hd (lt_min one_pos (div_pos C.epsilon_pos (by positivity))), hDegree, ?_⟩
  intro D κFlow ρFlow O hcausal huniform hη hShell hInit j
  let δ := O.dBeta
  have hδ : 0 ≤ δ := O.dBeta_pos.le
  have hη' := hη.trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := hη'.trans (min_le_left _ _)
  have hε : 2 * B * δ ≤ C.ε₀ := by
    rw [mul_comm (2 * B)]
    exact (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (hη'.trans (min_le_right _ _))
  have hδε : δ ≤ 2 * B * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 2 * B by linarith) hδ
  have hLocal (k : ℕ) : ((O.prescribedHistory.localCoefficients k).magnitude : ℝ) ≤ 2 * B * δ := by
    rw [mul_assoc]
    exact O.sourceLocalMagnitude_le_of_uniformBounds hcausal huniform hr k
  have hnorm := O.hasCausalNormalization_of_flowIsCausal hcausal huniform
  have hζ (k : ℕ) : ‖O.prescribedHistory.normalization k - 1‖ ≤ 2 * B * δ := by
    rw [O.prescribedNormalization_eq_of_flowIsCausal hcausal, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, ← hnorm.ratio_eq_scalarJet k]
    calc
      _ ≤ B * δ ^ 2 := huniform.2.2.2 k
      _ ≤ B * δ := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]) hBp.le
      _ ≤ _ := by linarith only [mul_nonneg hBp.le hδ]
  have hFlow := lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc
    D O.normalizedShells O.prescribedHistory O.initialInteraction j (2 * B * δ) δ hδ hδε hε
    (fun k _ => hShell k) (fun k _ => hζ k) (fun k _ => hLocal k) hInit
  exact hBudget D O.normalizedShells O.prescribedHistory O.initialInteraction δ hδ
    (hη.trans (min_le_left _ _)) j hFlow (fun k _ => hLocal k) j (Nat.le_succ j)

end TiltedIsing.Impl.Transfer

end
