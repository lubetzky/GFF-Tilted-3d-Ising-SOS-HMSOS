-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingSeries
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarFlow
import Mathlib.Tactic

/-! # Ordinary endpoint reserve for the sampled one-source expansion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The ordinary input in the differentiated recursion has mass
of order `dBeta` in the same degree weight as the marked contractions.
The bound is chosen from the calculus constants and the uniform
history bound before the member and scale. The initial trim
is measured at the chosen source degree weight
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOrdinaryBudget_of_initialTrim
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds Transfer.lastMode_commonF54SamplingKernel C)
    {K r : ℝ} (hK : 1 ≤ K) (hr : 0 < r) :
    ∃ B > 0, ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.UniformBounds K r → O.HasCausalNormalization K →
      0 ≤ O.dBeta → O.dBeta ≤ 1 → 2 * K * O.dBeta ≤ C.ε₀ →
      (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (O.normalizedShells j)) →
      (@JetKernel.trim Transfer.lastMode_commonF54SamplingKernel _
        O.initialInteraction D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0) ≤
          ENNReal.ofReal (3 * C.cS * O.dBeta) →
      ∀ j,
        let s := infraredScale D.shell j
        let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
        V.FiniteAt C.κ C.ρ s ∧ (V.normAt C.κ C.ρ s).toReal ≤ B * O.dBeta := by
  have hLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hdecay₀ : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hdecay : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos, sub_pos.mpr hdecay]
  let B := 3 * C.cS + C.C₁ * (C.CLoc * (2 * K)) ^ 2 + C.CLoc * (2 * K)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 < B := by dsimp only [B]; positivity [C.cS_pos]
  refine ⟨B, hB, ?_⟩
  intro D κFlow ρFlow O hcausal hflow hnorm hd hd₁ hsmall hshell htrim j s V
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hlocal k : ((O.prescribedHistory.localCoefficients k).magnitude : ℝ) ≤
      2 * K * O.dBeta := by
    simpa only [mul_assoc] using O.sourceLocalMagnitude_le_of_uniformBounds hcausal hflow hr k
  have hζ k : ‖O.prescribedHistory.normalization k - 1‖ ≤ 2 * K * O.dBeta := by
    let z := (criticalCausalNormalization
      (criticalCanonicalNormalizationJet D O.flow.history.lambda)).z (k + 1)
    have hratio : O.referenceNormalization (k + 1) / O.referenceNormalization k - 1 = z :=
      hnorm.ratio_eq_scalarJet k
    have hz : |z| ≤ K * O.dBeta ^ 2 := hratio ▸ hnorm.2.2 k
    rw [O.prescribedNormalization_eq_of_flowIsCausal hcausal k]
    change ‖(1 + (z : ℂ)) - 1‖ ≤ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [hz, mul_nonneg hK₀ hd, mul_nonneg hK₀ (mul_nonneg hd (sub_nonneg.mpr hd₁))]
  have hδε : O.dBeta ≤ 2 * K * O.dBeta := by
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hF54 := Transfer.lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc
    D O.normalizedShells O.prescribedHistory O.initialInteraction j (2 * K * O.dBeta) O.dBeta
    hd hδε hsmall (fun k _ => hshell k) (fun k _ => hζ k) (fun k _ => hlocal k) htrim
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let L := JetKernel.localize D.shell.p s (O.prescribedHistory.localCoefficients j)
  let R := (sourceRGIntegration D O.normalizedShells).irrelevantFlow D.shell
    O.prescribedHistory O.initialInteraction j
  have hR : R.normAt C.κ C.ρ s ≤ ENNReal.ofReal
      (jetFlowDecay ^ j * (3 * C.cS * O.dBeta) + C.C₁ * (C.CLoc * (2 * K * O.dBeta)) ^ 2) :=
    hF54.1 j (Nat.le_succ j)
  have hL : L.normAt C.κ C.ρ s ≤ ENNReal.ofReal (C.CLoc * (2 * K * O.dBeta)) :=
    (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ s hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal j) hLoc))
  have hL₀ : 0 ≤ C.CLoc * (2 * K * O.dBeta) := by positivity
  have hR₀ : 0 ≤ jetFlowDecay ^ j * (3 * C.cS * O.dBeta) +
      C.C₁ * (C.CLoc * (2 * K * O.dBeta)) ^ 2 := by positivity [C.cS_pos]
  have hbound : V.normAt C.κ C.ρ s ≤ ENNReal.ofReal (B * O.dBeta) := by
    change (L.add R).normAt C.κ C.ρ s ≤ _
    refine ((JetKernel.add_normAt_le L R C.κ C.ρ s hs.le).trans (add_le_add hL hR)).trans ?_
    rw [← ENNReal.ofReal_add hL₀ hR₀]
    apply ENNReal.ofReal_le_ofReal
    have hlinear := mul_le_of_le_one_left (show 0 ≤ 3 * C.cS * O.dBeta by positivity [C.cS_pos])
      (pow_le_one₀ hdecay₀ hdecay.le (n := j))
    have hquad : C.C₁ * (C.CLoc * (2 * K * O.dBeta)) ^ 2 ≤
        (C.C₁ * (C.CLoc * (2 * K)) ^ 2) * O.dBeta := by
      calc
        _ = (C.C₁ * (C.CLoc * (2 * K)) ^ 2) * O.dBeta ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)])
          (mul_nonneg hC₁ (sq_nonneg _))
    calc
      _ ≤ C.CLoc * (2 * K * O.dBeta) +
          (3 * C.cS * O.dBeta + (C.C₁ * (C.CLoc * (2 * K)) ^ 2) * O.dBeta) :=
        add_le_add le_rfl (add_le_add hlinear hquad)
      _ = _ := by dsimp only [B]; ring
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal (by positivity) hbound⟩

end TiltedIsing.Impl.RG
