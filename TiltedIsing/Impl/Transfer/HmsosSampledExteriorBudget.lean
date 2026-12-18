-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledExteriorPropagation
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarFlow
public import TiltedIsing.Impl.RG.JetKernelHistoryFlowBounds
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryBeta
import TiltedIsing.Impl.RG.ReferencePlanarFlowNormalization
import Mathlib.Tactic

/-! # Prescribed-history budgets for changing a first-step representative -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The finite estimate gives the convergence radius for every actual
sampled input at the prescribed history. Once the initial untrimmed kernel
is finite, the single-step estimate also gives every untrimmed successor.
This uses only the initial trim bound, with no matched-flow membership
requirement for the representative (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledExteriorBudget_of_initialTrim
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U : JetKernel D.shell.p)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hShell : ∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j))
    (hNorm : ∀ j, ‖A.normalization j - 1‖ ≤ ε)
    (hLocal : ∀ j, ((A.localCoefficients j).magnitude : ℝ) ≤ ε)
    (hFinite₀ : U.FiniteAt C.κ C.ρ (infraredScale D.shell 0))
    (hTrim : (@JetKernel.trim lastMode_commonF54SamplingKernel _ U D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) :
    0 ≤ C.inputRadius ∧
    C.c₁ / C.cΓ * C.inputRadius ≤ 1 ∧
    (∀ j, (coefficientRgSampledIntegratedKernel D g A U j).FiniteAt
      C.κ C.ρ (infraredScale D.shell j)) ∧
    (∀ j, (sourceRGSampledSourceFreeInput D g A U j).normAt
      C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal C.inputRadius) := by
  have hcR := @JetFlowCalculusBounds.cR_ge_one lastMode_commonF54SamplingKernel C hcalc
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let a := 3 * C.cS * δ
  have hε₀ := hδ.trans hδε
  have ha : 0 ≤ a := by dsimp [a]; positivity [C.cS_pos]
  have haε : a ≤ 3 * C.cS * ε := mul_le_mul_of_nonneg_left hδε (by positivity [C.cS_pos])
  have hLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hDecay₀ : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hDecay : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos, sub_pos.mpr hDecay]
  have hForcing (j : ℕ) : 0 ≤ jetFlowDecay ^ j * a + C.C₁ * (C.CLoc * ε) ^ 2 :=
    add_nonneg (mul_nonneg (pow_nonneg hDecay₀ _) ha) (mul_nonneg hC₁ (sq_nonneg _))
  have hRadius := jetFlowConstants_input_norm_radius C ε a hε₀ hε ha haε
  have hR₀ := (add_nonneg (mul_nonneg hLoc hε₀) (hForcing 0)).trans (by
    simpa only [add_assoc] using hRadius 0)
  have hsmall := (jetFlowConstants_inputRadius_small C hcR).le
  have hInput (j : ℕ) : (sourceRGSampledSourceFreeInput D g A U j).normAt
      C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal C.inputRadius := by
    let s := infraredScale D.shell j
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hflow := lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc D g A U j ε δ
      hδ hδε hε (fun k _ => hShell k) (fun k _ => hNorm k) (fun k _ => hLocal k) hTrim
    have hir := hflow.1 j (Nat.le_succ j)
    change (((JetKernel.localize D.shell.p s (A.localCoefficients j)).add
      ((sourceRGIntegration D g).irrelevantFlow D.shell A U j)).normAt C.κ C.ρ s) ≤ _
    have hloc := (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ s hs
      (A.localCoefficients j)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal j) hLoc))
    refine (JetKernel.add_normAt_le _ _ C.κ C.ρ s hs.le).trans
      ((add_le_add hloc hir).trans ?_)
    change ENNReal.ofReal (C.CLoc * ε) +
      ENNReal.ofReal (jetFlowDecay ^ j * a + C.C₁ * (C.CLoc * ε) ^ 2) ≤ _
    rw [← ENNReal.ofReal_add (mul_nonneg hLoc hε₀) (hForcing j)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_assoc] using hRadius j
  refine ⟨hR₀, hsmall, ?_, hInput⟩
  intro j
  cases j with
  | zero => exact hFinite₀
  | succ j =>
    exact coefficientRgSampledIntegratedKernel_finiteAt_succ_of_inputBound D g A U j
      (zero_lt_one.trans_le C.rho_ge_one) (hShell j)
      ((hNorm j).trans (hε.trans (C.epsilon_le.trans (min_le_left _ _))))
      (referencePlanar_markedTree_normalization_reserve C A j ε hε (fun k _ => hNorm k) j le_rfl)
      hR₀ hsmall (hInput j)

set_option backward.isDefEq.respectTransparency false in
/-- At the same small causal history, two compensated first-step representatives
with finite endpoints and the same initial low symbols have identical local
matching and signed sampled forcing. The two input bounds are derived from
their initial trims using the same calculus and the same shell radius. -/
theorem hmsosI103SampledExteriorHistoryComparisonAt_of_initialSymbols_and_trims
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hInitial : U.SymbolEquivalent (jetEnlargedSamplingRadius D 0) V)
    (hFinite : U.FiniteAt C.κ C.ρ (infraredScale D.shell 0) ∧
      V.FiniteAt C.κ C.ρ (infraredScale D.shell 0))
    (hTrimU : (@JetKernel.trim lastMode_commonF54SamplingKernel _ U D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ))
    (hTrimV : (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
    (∀ j, ‖A.normalization j - 1‖ ≤ ε) →
    (∀ j, ((A.localCoefficients j).magnitude : ℝ) ≤ ε) →
    HmsosI103SampledExteriorHistoryComparisonAt D U V H := by
  classical
  intro Dh R A g hShell hNorm hLocal
  obtain ⟨hR₀, hsmall, hU, hInU⟩ := hmsosI103SampledExteriorBudget_of_initialTrim C hcalc
    D g A U hδ hδε hε hShell hNorm hLocal hFinite.1 hTrimU
  obtain ⟨_, _, hV, hInV⟩ := hmsosI103SampledExteriorBudget_of_initialTrim C hcalc
    D g A V hδ hδε hε hShell hNorm hLocal hFinite.2 hTrimV
  have hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using @jetFlowConstants_normalization_one_reserve (jetF54SamplingKernel D) C
  exact hmsosI103SampledExteriorHistoryComparisonAt_of_initialSymbols D U V H
    C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) hreserve hInitial
    (fun j => ⟨hU j, hV j⟩) hShell (fun j => ⟨C.inputRadius, hR₀, hsmall, hInU j, hInV j⟩)

end TiltedIsing.Impl.Transfer
