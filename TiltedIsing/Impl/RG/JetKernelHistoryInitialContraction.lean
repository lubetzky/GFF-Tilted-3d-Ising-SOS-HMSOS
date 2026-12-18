-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryPolydisc
public import TiltedIsing.Impl.RG.JetKernelJointStepContraction
import Mathlib.Tactic

/-! # Uniform initial-input contraction along the finite history

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The one-step derivative rate is integrated on a common convex ball.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual seven-coordinate local embedding has the source's
degree-weighted bound in the full input chart. -/
theorem jetKernelLocalInput_norm_le
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (l : JetFlowLocalVector) :
    ‖jetKernelLocalInput p Q l‖ ≤ (6 * Q.ρ ^ 2 + Q.ρ ^ 4) * ‖l‖ := by
  have hb := (JetKernel.localize_normAt_le p Q.κ Q.ρ Q.s Q.scale_pos (jetFlowLocalDecode l)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (jetFlowLocalDecode_magnitude_le_norm l) (by positivity)))
  change ((JetKernel.localize p Q.s (jetFlowLocalDecode l)).normAt Q.κ Q.ρ Q.s).toReal ≤ _
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

set_option backward.isDefEq.respectTransparency false in
/-- All irrelevant inputs in the uniform flow ball see the same sharp
one-step contraction, even though the normalization coordinate varies
between different prescribed histories. -/
theorem jetKernelFiniteHistoryStep_initial_contraction
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (hcR : 1 ≤ C.cR)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀) (h : ℕ) (hj : h ≤ j)
    (l : JetFlowLocalVector) (η : ℂ) (hl : ‖l‖ ≤ ε)
    (hζ : ‖H.normalization h + η - 1‖ < 1 / 96)
    (I J : JetKernelTreeFlowSpace p C D h)
    (hI : ‖I‖ ≤ 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2)
    (hJ : ‖J‖ ≤ 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2) :
    ‖jetKernelFiniteHistoryStep C g D H j S hd htrim h hj ((I, l), η) -
      jetKernelFiniteHistoryStep C g D H j S hd htrim h hj ((J, l), η)‖ ≤
        jetFlowDecay * ‖I - J‖ := by
  let Q := jetKernelTreeFlowNormParameters C D h
  let R := 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2
  have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans hcR
  have hRp : 0 < C.cR := lt_of_lt_of_le zero_lt_one hcR
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hs := jetFlowConstants_inputRadius_small C hcR
  have hr : (2 * ‖H.normalization h + η‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have hh := jetSharp_normalization_reserve _ hζ.le
    linarith [C.gram_reserve]
  have hinput (K : JetKernelTreeFlowSpace p C D h) (hK : K ∈ closedBall 0 R) :
      ‖jetKernelFlowInputChart p Q (K, l)‖ ≤ C.inputRadius := by
    have hK' : ‖K‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hK
    have hb := jetKernelLocalInput_norm_le p Q l
    change ‖jetKernelIrrelevantInput p Q K + jetKernelLocalInput p Q l‖ ≤ _
    apply (norm_add_le _ _).trans
    change ‖K‖ + ‖jetKernelLocalInput p Q l‖ ≤ _
    apply (add_le_add hK' (hb.trans (mul_le_mul_of_nonneg_left hl hL))).trans
    have hh := jetFlowConstants_input_norm_radius C ε (3 * C.cS * ε) hε hεC
      (by positivity [C.cS_pos]) le_rfl 0
    simpa only [pow_zero, one_mul, R, Q, jetKernelTreeFlowNormParameters,
      JetFlowConstants.CLoc, add_comm, add_left_comm, add_assoc] using hh
  have hb := (S h hj).jointHistoryStep_lipschitz_of_input_bound Q C.κ_pos D (h + 1)
    (hd h hj) C.gram_reserve C.cR hRp
    (by intro K; simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ] using htrim h hj K)
    (H.normalization h) η hζ hr l R C.inputRadius jetFlowDecay hs.le
    (jetFlowConstants_derivative_rate_le C C.inputRadius le_rfl) hinput I J hI hJ
  let e := jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)
  change ‖e (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj ((I, l), η)) -
    e (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj ((J, l), η))‖ ≤ _
  rw [← map_sub, e.norm_map]
  exact hb

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelLocalInput_norm_le`

```lean
theorem jetKernelLocalInput_norm_le
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (l: JetFlowLocalVector):
 ‖jetKernelLocalInput p Q l‖ ≤ (6 * Q.ρ ^ 2 + Q.ρ ^ 4) * ‖l‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryStep_initial_contraction`

```lean
theorem jetKernelFiniteHistoryStep_initial_contraction
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (hcR: 1 ≤ C.cR)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (ε : ℝ) (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀) (h: ℕ) (hj: h ≤ j)
 (l: JetFlowLocalVector) (η : ℂ) (hl: ‖l‖ ≤ ε)
 (hζ : ‖H.normalization h + η - 1‖ < 1 / 96)
 (I J: JetKernelTreeFlowSpace p C D h)
 (hI: ‖I‖ ≤ 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2)
 (hJ: ‖J‖ ≤ 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2):
 ‖jetKernelFiniteHistoryStep C g D H j S hd htrim h hj ((I, l), η) -
 jetKernelFiniteHistoryStep C g D H j S hd htrim h hj ((J, l), η)‖ ≤
 jetFlowDecay * ‖I - J‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
