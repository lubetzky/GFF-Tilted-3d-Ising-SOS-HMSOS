-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryAnalytic
public import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # Analytic finite-flow witnesses on the full history polydisc

Theorem 5.17 [`thm:conditional-renormalized-trees`]. This assembles the norm,
domain, signed identification and finite-composition analyticity proofs.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual finite history map is analytic throughout the polydisc,
represents the signed kernel recursion there, and has the uniform flow
bound. The beta and initial-input Lipschitz clauses are separate. -/
theorem jetKernelFiniteHistoryMap_on_polydisc
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (hcR : 1 ≤ C.cR)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)) :
    (∀ h (hh : h ≤ j + 1),
      AnalyticOnNhd ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh)
        (jetFlowAnalyticPolydisc C H j ε)) ∧
    (∀ x ∈ jetFlowAnalyticPolydisc (E := JetKernelTreeFlowSpace p C D 0) C H j ε,
      ∀ h (hh : h ≤ j + 1),
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h ∧
      ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x‖ ≤
        jetFlowDecay ^ h * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2) := by
  have hs := jetFlowConstants_inputRadius_small C hcR
  have hN : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hε96 : ε ≤ 1 / 96 := hεC.trans (C.epsilon_le.trans (min_le_left _ _))
  have hζ (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
      (hx : x ∈ jetFlowAnalyticPolydisc C H j ε) (a : Fin (j + 1)) :
      ‖H.normalization a + (x.2 a).2 - 1‖ < 1 / 96 := (hx.2 a).2.trans_le hε96
  constructor
  · intro h hh x hx
    have hb := jetFlow_polydisc_bounds C g D H j ε hε hεC S hd htrim hs.le x hx
    exact jetKernelFiniteHistoryMap_analyticAt_of_input_bound C g D H j S hd htrim
      x C.inputRadius hN hs (hζ x hx) hb.2 h hh
  · intro x hx h hh
    have hb := jetFlow_polydisc_bounds C g D H j ε hε hεC S hd htrim hs.le x hx
    have he := jetKernelFiniteHistoryMap_kernel_of_input_bound C g D H j S hd htrim
      x C.inputRadius hN hs.le (hζ x hx) hb.2 h hh
    refine ⟨he, ?_⟩
    have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans hcR
    have hq0 : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
    have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity [C.c₁_pos, C.cΓ_pos]
    change ((jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val.normAt
      C.κ C.ρ (infraredScale D h)).toReal ≤ _
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hb.1 h hh)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryMap_on_polydisc`

```lean
theorem jetKernelFiniteHistoryMap_on_polydisc
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (hcR: 1 ≤ C.cR)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)):
 (∀ h (hh: h ≤ j + 1),
 AnalyticOnNhd ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh)
 (jetFlowAnalyticPolydisc C H j ε)) ∧
 (∀ x ∈ jetFlowAnalyticPolydisc (E := JetKernelTreeFlowSpace p C D 0) C H j ε,
 ∀ h (hh: h ≤ j + 1),
 (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2) x.1.val h ∧
 ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh x‖ ≤
 jetFlowDecay ^ h * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
