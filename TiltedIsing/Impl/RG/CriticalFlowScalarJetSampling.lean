-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowScalarJetStep
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Scalar bound in the sampled reference recursion

The scalar contribution after a reference shell integration is quadratic
in the actual radius of the prescribed quartic history.
-/

public section
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

/-- With zero initial irrelevant interaction, the flow-bound irrelevant
bound and the one-step scalar cancellation give a square of the
actual quartic-history radius. The constants precede the history. -/
theorem criticalReferenceComplexScalarReadout_sampled_le_of_theoremOne
    [JetSamplingKernel] (C : JetFlowConstants) :
    ∃ K > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (H : JetKernelPrescribedHistory)
      (j : ℕ) (ε : ℝ),
      0 ≤ ε → ε ≤ C.ε₀ →
      (∃ l : ℂ, H.localCoefficients j = ⟨0, 0, l⟩ ∧ ‖l‖ ≤ ε) →
      JetKernelTreeShellControl (g j) C.κ (infraredScale D.shell j) C.c₁ C.cΓ →
      JetFlowTheorem1StatementWithSampling C g D.shell H (JetKernel.zero D.shell.p) j ε 0 →
      (C.c₁ / C.cΓ) * ((C.CLoc + C.C₁ * C.CLoc ^ 2) * ε) ≤ 1 →
      let G := jetKernelCanonicalIntegration g
      let U := G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j)
      ‖(-(U.localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
        linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤
        K * ε ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  obtain ⟨CL, hCL, hb⟩ := criticalReferenceComplexScalarReadout_le_of_oneStepEstimate C.κ C.κ_pos
  let L := C.CLoc + C.C₁ * C.CLoc ^ 2
  let K := 1 + CL * C.ρ⁻¹ ^ 2 *
    (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 *
      (C.C₁ * C.CLoc ^ 2) + 2 * (C.c₁ / C.cΓ) * L ^ 2)
  have hC₁ : 0 < C.C₁ := by
    have hq : jetFlowDecay < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hR : 0 < C.cR := by
      unfold JetFlowConstants.cR
      exact mul_pos (by positivity [C.cS_pos]) (C.mom₁_pos.trans_le (le_max_left _ _))
    unfold JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos, sub_pos.mpr hq]
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  refine ⟨K, by dsimp [K]; positivity [C.c₁_pos, C.cΓ_pos], ?_⟩
  intro D g H j ε he heC hl S hT hsmall
  obtain ⟨l, hloc, hl⟩ := hl
  let G := jetKernelCanonicalIntegration g
  let I := G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) j
  let s := infraredScale D.shell j
  let V := (JetKernel.localize D.shell.p s ⟨0, 0, l⟩).add I
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hI : I.normAt C.κ C.ρ s ≤ ENNReal.ofReal (C.C₁ * (C.CLoc * ε) ^ 2) := by
    simpa only [zero_mul, mul_zero, zero_add] using hT.1 j (Nat.le_succ j)
  have he' : ε ≤ 1 := heC.trans (C.epsilon_le.trans ((min_le_left _ _).trans (by norm_num)))
  have hV : V.normAt C.κ C.ρ s ≤ ENNReal.ofReal (L * ε) := by
    apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans
    have hlocNorm := JetKernel.localize_normAt_le_of_coefficients_le D.shell.p C.κ C.ρ s hs
      ⟨0, 0, l⟩ ε he (fun _ => by simpa using he) (fun _ _ => by simpa using he) hl
    change (JetKernel.localize D.shell.p s ⟨0, 0, l⟩).normAt C.κ C.ρ s ≤
      ENNReal.ofReal (C.CLoc * ε) at hlocNorm
    apply (add_le_add hlocNorm hI).trans
    rw [← ENNReal.ofReal_add (mul_nonneg hLoc he) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : ε ^ 2 ≤ ε := by nlinarith
    have hmult := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C.C₁ * C.CLoc ^ 2 by positivity)
    dsimp [L]
    nlinarith only [hmult]
  have hε96 : ε ≤ 1 / 96 := heC.trans (C.epsilon_le.trans (min_le_left _ _))
  have hζ : ‖(1 : ℂ) - 1‖ ≤ ε := by simpa using he
  have hres : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have hh := jetSharp_normalization_reserve (1 : ℂ) (hζ.trans hε96)
    linarith [C.gram_reserve]
  have hflow : G.flowInput D.shell H (JetKernel.zero D.shell.p) j = V := by
    unfold G JetKernelIntegration.flowInput V I s
    rw [hloc]
  change ‖(-((G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j)).localReadout
      (infraredScale D.shell (j + 1))).slope 0 0) /
        linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤ _
  rw [hflow]
  apply (hb D g j I l C.ρ C.c₁ C.cΓ jetKernelOneStepSelfConstant ε
    (L * ε) (C.C₁ * (C.CLoc * ε) ^ 2) (S.oneStepEstimate C.ρ ε 1 hCρ hε96)
    he hres C.rho_ge_one hCs (by positivity) (by positivity) hV hI
    (G.irrelevantFlow_isIrrelevant D.shell H (JetKernel.zero D.shell.p) j)
    (div_nonneg C.c₁_pos.le C.cΓ_pos.le) hsmall).trans
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  dsimp [K]
  calc
    _ = (CL * C.ρ⁻¹ ^ 2 *
        (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 *
          (C.C₁ * C.CLoc ^ 2) + 2 * (C.c₁ / C.cΓ) * L ^ 2)) * ε ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

/-- The real scalar bound used in the physical history follows from
the estimate before taking the real part. -/
theorem criticalReferenceScalarReadout_sampled_le_of_theoremOne
    [JetSamplingKernel] (C : JetFlowConstants) :
    ∃ K > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (H : JetKernelPrescribedHistory)
      (j : ℕ) (ε : ℝ),
      0 ≤ ε → ε ≤ C.ε₀ →
      (∃ l : ℂ, H.localCoefficients j = ⟨0, 0, l⟩ ∧ ‖l‖ ≤ ε) →
      JetKernelTreeShellControl (g j) C.κ (infraredScale D.shell j) C.c₁ C.cΓ →
      JetFlowTheorem1StatementWithSampling C g D.shell H (JetKernel.zero D.shell.p) j ε 0 →
      (C.c₁ / C.cΓ) * ((C.CLoc + C.C₁ * C.CLoc ^ 2) * ε) ≤ 1 →
      |criticalReferenceScalarReadout D j
        ((jetKernelCanonicalIntegration g).integration j
          ((jetKernelCanonicalIntegration g).flowInput D.shell H (JetKernel.zero D.shell.p) j))| ≤
        K * ε ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  obtain ⟨K, hK, h⟩ := criticalReferenceComplexScalarReadout_sampled_le_of_theoremOne C
  refine ⟨K, hK, ?_⟩
  intro D g H j ε he heC hl S hT hsmall
  apply (Complex.abs_re_le_norm _).trans
  simpa only [neg_div, norm_neg] using h D g H j ε he heC hl S hT hsmall

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `criticalReferenceScalarReadout_sampled_le_of_theoremOne`

```lean
theorem criticalReferenceScalarReadout_sampled_le_of_theoremOne
    [JetSamplingKernel] (C : JetFlowConstants) :
    ∃ K > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (H : JetKernelPrescribedHistory)
      (j : ℕ) (ε : ℝ),
      0 ≤ ε → ε ≤ C.ε₀ →
      (∃ l : ℂ, H.localCoefficients j = ⟨0, 0, l⟩ ∧ ‖l‖ ≤ ε) →
      JetKernelTreeShellControl (g j) C.κ (infraredScale D.shell j) C.c₁ C.cΓ →
      JetFlowTheorem1StatementWithSampling C g D.shell H (JetKernel.zero D.shell.p) j ε 0 →
      (C.c₁ / C.cΓ) * ((C.CLoc + C.C₁ * C.CLoc ^ 2) * ε) ≤ 1 →
      |criticalReferenceScalarReadout D j
        ((jetKernelCanonicalIntegration g).integration j
          ((jetKernelCanonicalIntegration g).flowInput D.shell H (JetKernel.zero D.shell.p) j))| ≤
        K * ε ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
```

The potential is initialized at zero irrelevant input. The quartic-history radius is `ε`. The sampled flow bounds control the irrelevant input. The conclusion bounds the unrescaled slope readout at shell `j`, with the constant chosen before the data.
-/
