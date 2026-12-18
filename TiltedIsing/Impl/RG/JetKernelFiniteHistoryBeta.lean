-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryPolydisc
import Mathlib.Tactic

/-! # The finite-history beta witness

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The beta function is read
before trimming, using the actual joint untrimmed nonlinear series.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The fixed-reference beta series satisfies the Gram reserve. -/
theorem jetFlowConstants_normalization_one_reserve (C : JetFlowConstants) :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
  have hh := jetSharp_normalization_reserve (1 : ℂ) (by norm_num)
  simp only [norm_one, mul_one] at hh
  linarith [C.gram_reserve]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
  (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

/-- Actual beta readout composed with the preceding finite trajectory. -/
@[expose] noncomputable def jetKernelFiniteHistoryBetaMap
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) : JetFlowLocalVector :=
  (S j le_rfl).jointHistoryBeta (jetKernelTreeFlowNormParameters C D j) C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le
    (by intro K hK; exact hread K hK) (H.normalization j)
    ((jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega) x,
      jetFlowLocalEncode (H.localCoefficients j) + (x.2 ⟨j, by omega⟩).1),
        (x.2 ⟨j, by omega⟩).2)

set_option backward.isDefEq.respectTransparency false in
/-- The finite beta witness is jointly analytic on the entire source
polydisc, with its domain conditions discharged by the actual flow bound. -/
theorem jetKernelFiniteHistoryBetaMap_analyticOnNhd
    (hcR : 1 ≤ C.cR) (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀) :
    AnalyticOnNhd ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread)
      (jetFlowAnalyticPolydisc C H j ε) := by
  obtain ⟨hFa, hmodel⟩ := jetKernelFiniteHistoryMap_on_polydisc C hcR g D H j ε hε hεC S hd htrim
  intro x hx
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let Q := jetKernelTreeFlowNormParameters C D j
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega) x
  let l := jetFlowLocalEncode (H.localCoefficients j) + (x.2 a).1
  have hl : jetFlowLocalDecode l = (jetFlowHistoryAdd H j x.2).localCoefficients j := by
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
  have hVlt : ‖jetKernelFlowInputChart p Q (I, l)‖ < (C.c₁ / C.cΓ)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (div_pos C.c₁_pos C.cΓ_pos)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hV (div_pos C.c₁_pos C.cΓ_pos).le, hs]
  have hz : H.normalization j + (x.2 a).2 ≠ 0 := by
    intro he
    have hh := ((hx.2 a).2.trans_le hεC).trans_le (C.epsilon_le.trans (min_le_left _ _))
    rw [he] at hh
    norm_num at hh
  let ev : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j →L[ℂ]
      JetFlowLocalVector × ℂ :=
    (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ _ _)
  have heva := ev.analyticAt x
  have hla : AnalyticAt ℂ
      (fun z : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j =>
        jetFlowLocalEncode (H.localCoefficients j) + (ev z).1) x := analyticAt_const.add
    (((ContinuousLinearMap.fst ℂ JetFlowLocalVector ℂ).analyticAt (ev x)).comp heva)
  have hηa := ((ContinuousLinearMap.snd ℂ JetFlowLocalVector ℂ).analyticAt (ev x)).comp heva
  have hBa := (S j le_rfl).jointHistoryBeta_analyticAt Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le
    (by intro K hK; exact hread K hK) (H.normalization j) I l (x.2 a).2 hz hVlt
  exact hBa.comp_of_eq (((hFa j (by omega) x hx).prod hla).prod hηa) rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowConstants_normalization_one_reserve`

```lean
theorem jetFlowConstants_normalization_one_reserve (C: JetFlowConstants):
 (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryBetaMap_analyticOnNhd`

```lean
theorem jetKernelFiniteHistoryBetaMap_analyticOnNhd
 (hcR: 1 ≤ C.cR) (ε : ℝ) (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀):
 AnalyticOnNhd ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread)
 (jetFlowAnalyticPolydisc C H j ε)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
