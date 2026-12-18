-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryBeta
import Mathlib.Tactic

/-! # The finite beta witness is the actual beta recursion

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The readout excludes the
normalized carry exactly, and uses the output scale of the canonical recursion.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A constant shell family at index zero is the actual shell at h. -/
theorem jetKernelCanonicalIntegration_at_zero
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun _ => g h)).integration 0 V =
      (jetKernelCanonicalIntegration g).integration h V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration]

set_option backward.isDefEq.respectTransparency false in
/-- Signed identification of the analytic beta witness everywhere on
the source's prescribed-history polydisc. -/
theorem jetKernelFiniteHistoryBetaMap_eq
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (hcR : 1 ≤ C.cR)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
      ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
    (hx : x ∈ jetFlowAnalyticPolydisc C H j ε) :
    jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x =
      jetFlowLocalEncode (jetFlowBetaFromWithSampling (jetKernelCanonicalIntegration g) D
        (jetFlowHistoryAdd H j x.2) x.1.val j) := by
  let Q := jetKernelTreeFlowNormParameters C D j
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega) x
  let l := jetFlowLocalEncode (H.localCoefficients j) + (x.2 a).1
  have hmodel := (jetKernelFiniteHistoryMap_on_polydisc C hcR g D H j ε hε hεC S hd htrim).2
  have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients j := by
    simp only [jetFlowHistoryAdd, dite_eq_left (show j < j + 1 by omega)]
    rfl
  have hz : (jetFlowHistoryAdd H j x.2).normalization j = H.normalization j + (x.2 a).2 := by
    simp only [jetFlowHistoryAdd, dite_eq_left (show j < j + 1 by omega)]
    rfl
  have hVe : (jetKernelFlowInputChart p Q (I, l)).val =
      (JetKernel.localize p (infraredScale D j)
        ((jetFlowHistoryAdd H j x.2).localCoefficients j)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val j) := by
    rw [jetKernelFlowInputChart_kernel, hl, show I.val = _ from (hmodel x hx j (by omega)).1]
    apply JetKernel.ext_value
    funext n b y
    exact add_comm _ _
  have hs := jetFlowConstants_inputRadius_small C hcR
  have hN : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hV : ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ C.inputRadius := by
    have hb := (jetFlow_polydisc_bounds C g D H j ε hε hεC S hd htrim hs.le x hx).2 j le_rfl
    rw [← hVe] at hb
    change (jetKernelFlowInputChart p Q (I, l)).val.normAt Q.κ Q.ρ Q.s ≤ _ at hb
    rw [jetKernelFiniteInputSpace_norm_eq Q] at hb
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hN] using ht
  have hvsmall : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hV (div_pos C.c₁_pos C.cΓ_pos).le).trans hs.le
  have he := (S j le_rfl).jointBetaReadoutMap_eq Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le
    (by intro K hK; exact hread K hK) (jetKernelFlowInputChart p Q (I, l))
    (H.normalization j + (x.2 a).2) hvsmall
  change jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x = _ at he
  change _ = jetFlowLocalEncode
    (((((jetKernelCanonicalIntegration (fun _ => g j)).integration 0
      (jetKernelFlowInputChart p Q (I, l)).val).normalize (H.normalization j + (x.2 a).2)).add
        (((jetKernelFlowInputChart p Q (I, l)).val.normalize (H.normalization j + (x.2 a).2)).smul (-1))).localReadout
          (infraredScale D j / 2)) at he
  rw [hVe, jetKernelCanonicalIntegration_at_zero, ← hz, ← infraredScale_succ] at he
  exact he

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelCanonicalIntegration_at_zero`

```lean
theorem jetKernelCanonicalIntegration_at_zero
 {p: Fin 2 → ℝ × ℝ} (g: ℕ → JetKernelOneStepPairingData p) (h: ℕ)
 (V: JetKernel p):
 (jetKernelCanonicalIntegration (fun _ => g h)).integration 0 V =
 (jetKernelCanonicalIntegration g).integration h V
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryBetaMap_eq`

```lean
theorem jetKernelFiniteHistoryBetaMap_eq
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (hcR: 1 ≤ C.cR)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (hread: ∀ K: JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
 ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude: ℝ) ≤
 ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
 (hx: x ∈ jetFlowAnalyticPolydisc C H j ε):
 jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread x =
 jetFlowLocalEncode (jetFlowBetaFromWithSampling (jetKernelCanonicalIntegration g) D
 (jetFlowHistoryAdd H j x.2) x.1.val j)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
