-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements

/-! # Transport of the full trajectory to the physical chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Changing from the common sampler to the physical chart sampler preserves
the irrelevant interaction at every stage of the same prescribed flow
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_commonF54IrrelevantFlow_eq_on_chart {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : AdaptedInfraredCutoffData)
    (H : JetKernelPrescribedHistory) (V : JetKernel p) (j : ℕ) :
    @JetKernelIntegration.irrelevantFlow lastMode_commonF54SamplingKernel p G D.shell H V j =
      @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) p G D.shell H V j := by
  induction j with
  | zero => exact lastMode_commonF54Trim_eq_on_chart V D 0
  | succ j ih =>
    simp only [JetKernelIntegration.irrelevantFlow, ih]
    exact lastMode_commonF54Trim_eq_on_chart _ D (j + 1)

/-- The inputs retain the same local terms as well as the same irrelevant
interaction when the physical shell chart is installed. -/
theorem lastMode_commonF54FlowInput_eq_on_chart {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : AdaptedInfraredCutoffData)
    (H : JetKernelPrescribedHistory) (V : JetKernel p) (j : ℕ) :
    @JetKernelIntegration.flowInput lastMode_commonF54SamplingKernel p G D.shell H V j =
      @JetKernelIntegration.flowInput (jetF54SamplingKernel D) p G D.shell H V j := by
  simp only [JetKernelIntegration.flowInput, lastMode_commonF54IrrelevantFlow_eq_on_chart]

/-- The finite-prefix estimates proved at the common constants
apply to the actual chartwise recursion, including its beta readout. -/
theorem lastMode_commonF54TheoremOne_iff_on_chart {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (g : ℕ → JetKernelOneStepPairingData p)
    (D : AdaptedInfraredCutoffData) (H : JetKernelPrescribedHistory)
    (V : JetKernel p) (J : ℕ) (ε δ : ℝ) :
    @JetFlowTheorem1StatementWithSampling lastMode_commonF54SamplingKernel p C g D.shell H V J ε δ ↔
      @JetFlowTheorem1StatementWithSampling (jetF54SamplingKernel D) p C g D.shell H V J ε δ := by
  simp only [JetFlowTheorem1StatementWithSampling, JetKernelIntegration.flowBeta,
    JetKernelIntegration.flowOutput, lastMode_commonF54IrrelevantFlow_eq_on_chart,
    lastMode_commonF54FlowInput_eq_on_chart]

end TiltedIsing.Impl.Transfer
