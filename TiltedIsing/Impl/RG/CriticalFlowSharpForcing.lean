-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowInitialComparison
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalEstimate
public import TiltedIsing.Impl.RG.CriticalFlowScalarJetStep
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import Mathlib.Tactic

/-! # Flat-history forcing with an initial endpoint, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
namespace TiltedIsing.Impl.RG

/-- The two signed representations and the positive initial-root bound
give the initial-endpoint contribution to the weighted forcing.
The two-history estimate at the actual quartic size pays for the
zero-endpoint force, including the case of a vanishing quartic. -/
theorem sourceCriticalFlatEndpoint_le_of_treeStatements_and_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (κ ρ : ℝ) {ε C t C₁ δ : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ) (ht : |t| ≤ ε)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C)
    (hrep : let H := sourceCriticalHistoryOfCoordinates t 0
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρ j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρ j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C₁ δ j) :
    ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D V
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
      max C (2 * C₁) * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
  intro j
  let H := sourceCriticalHistoryOfCoordinates t 0
  let F := jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
  let F₀ := jetFlowLocalEncode
    (sourceSampledCausalCriticalBeta D (JetKernel.zero D.shell.p) H j)
  have hw : 0 ≤ criticalFlowHistoryWeight j := by unfold criticalFlowHistoryWeight; positivity
  have hpow : criticalFlowHistoryWeight j * (2 : ℝ) ^ (-shortMemoryExponent * j) ≤ 1 := by
    unfold criticalFlowHistoryWeight
    rw [← Real.rpow_natCast (2 ^ criticalHistoryExponent) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_zero (2 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    norm_num [criticalHistoryExponent, shortMemoryExponent]
    nlinarith
  have hd := sourceCausalCriticalBeta_sub_zeroEndpoint_le_of_treeStatements
    D V H κ ρ C₁ δ j hC₁ hδ (hrep j)
  have hf := sourceCriticalFlatZeroEndpoint_le_of_uniformTwoHistory
    D hε hC ht hzero j
  have htri : ‖F‖ ≤ ‖F - F₀‖ + ‖F₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F - F₀) F₀
  change criticalFlowHistoryWeight j * ‖F‖ ≤ _
  calc
    _ ≤ criticalFlowHistoryWeight j * ‖F - F₀‖ + criticalFlowHistoryWeight j * ‖F₀‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left htri hw
    _ ≤ 2 * C₁ * δ + C * (infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
      apply add_le_add _ hf
      calc
        _ ≤ criticalFlowHistoryWeight j * (2 * C₁ * δ * (2 : ℝ) ^ (-shortMemoryExponent * j)) :=
          mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hd) hw
        _ = 2 * C₁ * δ * (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-shortMemoryExponent * j)) := by ring
        _ ≤ 2 * C₁ * δ := mul_le_of_le_one_right (mul_nonneg (by positivity) hδ) hpow
    _ ≤ _ := by
      have hs : 0 ≤ infraredScale (criticalHalfCutoff D).shell 0 := (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
      rw [add_assoc δ, mul_add (max C (2 * C₁)) δ]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### sourceCriticalFlatEndpoint_le_of_treeStatements_and_twoHistory

```lean
theorem sourceCriticalFlatEndpoint_le_of_treeStatements_and_twoHistory
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (κ ρ : ℝ) {ε C t C₁ δ : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ) (ht : |t| ≤ ε)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C)
    (hrep : let H := sourceCriticalHistoryOfCoordinates t 0
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρ j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρ j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C₁ δ j) :
    ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D V
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
      max C (2 * C₁) * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2)
```

See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The actual flat history is fixed by t. The weighted force bound retains all three terms of a. The zero-endpoint force is bounded by the uniform two-history size estimate at the actual quartic radius.
-/
