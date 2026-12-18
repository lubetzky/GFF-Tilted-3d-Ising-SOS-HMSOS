-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelStepDerivativeRate
public import TiltedIsing.Impl.RG.JetKernelSharpFlowBound
import Mathlib.Tactic

/-! # Uniform bounds for the independently variable initial kernel

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The initial
irrelevant input is arbitrary in its genuine norm; no physical-endpoint
representation is required for the analytic polydisc.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The uniform full-input radius supplied by the flow constant record. -/
@[expose] noncomputable def JetFlowConstants.inputRadius (C : JetFlowConstants) : ℝ :=
  (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀

/-- The polydisc and the scalar flow supersolution stay in the common
full-input ball, independently of the terminal scale. -/
theorem jetFlowConstants_input_norm_radius (C : JetFlowConstants) (ε A : ℝ)
    (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀) (hA : 0 ≤ A) (hAε : A ≤ 3 * C.cS * ε)
    (h : ℕ) :
    C.CLoc * ε + jetFlowDecay ^ h * A + C.C₁ * (C.CLoc * ε) ^ 2 ≤ C.inputRadius := by
  have hcR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos]
  have hlam : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hsq : ε ^ 2 ≤ C.ε₀ ^ 2 := pow_le_pow_left₀ hε hεC 2
  have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₁ (sq_nonneg C.CLoc))
  have hh' := mul_le_mul_of_nonneg_left hεC (by positivity [C.cS_pos] : 0 ≤ C.CLoc + 3 * C.cS)
  have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq1.le (n := h)) hA
  dsimp [JetFlowConstants.inputRadius]
  nlinarith only [hAε, hh, hh', hp]

/-- The finite-history bound applies to every finite irrelevant initial
input, with its actual norm in the decaying term. Shell control and
trimming are the already proved one-step ingredients. -/
theorem jetFlowFrom_norm_bound_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (j : ℕ) (ε A : ℝ)
    (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀) (hA : 0 ≤ A) (hAε : A ≤ 3 * C.cS * ε)
    (hI : I.IsIrrelevant)
    (hinit : I.normAt C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal A)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ ε)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hbranch : (C.c₁ / C.cΓ) * C.inputRadius ≤ 1) :
    ∀ h, h ≤ j + 1 → (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I h).normAt
      C.κ C.ρ (infraredScale D h) ≤
        ENNReal.ofReal (jetFlowDecay ^ h * A + C.C₁ * (C.CLoc * ε) ^ 2) := by
  have hcR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos]
  have hlam : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  let l := C.CLoc * ε
  let forcing := C.C₁ * l ^ 2
  have hf : forcing = 4 * C.cR * (C.c₁ / C.cΓ) * l ^ 2 / (1 - jetFlowDecay) := by
    dsimp [forcing, JetFlowConstants.C₁]
    ring
  have hM : l + A + forcing ≤ C.inputRadius := by
    have hsq : ε ^ 2 ≤ C.ε₀ ^ 2 := pow_le_pow_left₀ hε hεC 2
    have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₁ (sq_nonneg C.CLoc))
    have hh' := mul_le_mul_of_nonneg_left hεC (by positivity [C.cS_pos] : 0 ≤ C.CLoc + 3 * C.cS)
    dsimp [l, forcing, JetFlowConstants.inputRadius]
    nlinarith only [hAε, hh, hh']
  have hsmall : (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 +
        4 * C.cR * (C.c₁ / C.cΓ) * (A + forcing) ≤ jetFlowDecay := by
    have hh := jetFlowConstants_derivative_rate_le C (A + forcing)
      (by dsimp [JetFlowConstants.inputRadius] at hM; dsimp [l] at hM; nlinarith [mul_nonneg hL hε])
    unfold jetKernelSelfConstant at hh
    nlinarith only [hh]
  have hbranch' : (C.c₁ / C.cΓ) * (l + A + forcing) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hM hlam).trans hbranch
  have hε96 : ε ≤ 1 / 96 := hεC.trans (C.epsilon_le.trans (min_le_left _ _))
  have hb := jetCanonicalIrrelevant_bound_through_of_sharp_step g D H I j C.κ C.ρ
    ((2 : ℝ) ^ (-(15 / 16 : ℝ))) C.cR jetKernelOneStepSelfConstant
    (Real.sqrt C.cΓ / C.ρ) (C.c₁ / C.cΓ) l A jetFlowDecay hcR hlam
    (mul_nonneg hL hε) hA hq hq1
    (by rw [← hf]; exact hsmall) (by rw [← hf]; exact hbranch')
    (by simpa only [JetKernelIntegration.irrelevantFlow, hI.trim_eq] using hinit)
    (by
      intro h hh
      exact (JetKernel.localize_normAt_le p C.κ C.ρ _
        (div_pos D.dStar.property (by positivity)) _).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal h hh) hL)))
    (by
      intro h hh i x hi hx hiI hxV hs
      have hr : (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
          4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
        have hz := jetSharp_normalization_reserve _ ((hζ h hh).trans hε96)
        linarith [C.gram_reserve]
      exact jetCanonicalIrrelevant_step_of_oneStepNormEstimate g D H I h C.κ C.ρ
        C.c₁ C.cΓ jetKernelOneStepSelfConstant ε C.cR i x C.κ_pos
        (lt_of_lt_of_le zero_lt_one C.rho_ge_one) hcR
        (by have hz := jetKernelOneStep_le_self_constant 0; norm_num at hz; linarith)
        hi hx hlam (hd h hh) hε96 (hζ h hh) hr
        ((S h hh).oneStepEstimate C.ρ ε (H.normalization h)
          (lt_of_lt_of_le zero_lt_one C.rho_ge_one) hε96) (htrim h hh) hiI hxV hs)
  intro h hh
  have he := jetFlowFrom_eq_irrelevantFlowWithSampling (jetKernelCanonicalIntegration g) D H I h
  rw [hI.trim_eq] at he
  rw [he]
  simpa only [← hf, forcing, l] using hb h hh

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowConstants_input_norm_radius`

```lean
theorem jetFlowConstants_input_norm_radius (C: JetFlowConstants) (ε A: ℝ)
 (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀) (hA: 0 ≤ A) (hAε : A ≤ 3 * C.cS * ε)
 (h: ℕ):
 C.CLoc * ε + jetFlowDecay ^ h * A + C.C₁ * (C.CLoc * ε) ^ 2 ≤ C.inputRadius
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFlowFrom_norm_bound_of_shellControl`

```lean
theorem jetFlowFrom_norm_bound_of_shellControl
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (I: JetKernel p) (j: ℕ) (ε A: ℝ)
 (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀) (hA: 0 ≤ A) (hAε : A ≤ 3 * C.cS * ε)
 (hI: I.IsIrrelevant)
 (hinit: I.normAt C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal A)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ ε)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ ε)
 (hbranch: (C.c₁ / C.cΓ) * C.inputRadius ≤ 1):
 ∀ h, h ≤ j + 1 → (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I h).normAt
 C.κ C.ρ (infraredScale D h) ≤
 ENNReal.ofReal (jetFlowDecay ^ h * A + C.C₁ * (C.CLoc * ε) ^ 2)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
