-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryBetaBounds
import Mathlib.Tactic

/-! # Initial-input beta differences

 Integrate the proved actual beta derivative
on the convex ball of admissible initial irrelevant kernels.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

variable (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

include bounds

/-- Actual beta initial-input differences have uniform short memory. -/
theorem jetKernelFiniteHistoryBetaMap_initial_difference_closed
    (u v : JetKernelTreeFlowSpace p C D 0)
    (hu : ‖u‖ ≤ 3 * C.cS * C.ε₀) (hv : ‖v‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    ‖jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread (u, 0) -
      jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread (v, 0)‖ ≤
        (C.calculusBetaConstant * jetFlowDecay ^ j) * ‖u - v‖ := by
  let B := jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread
  let f := fun K : JetKernelTreeFlowSpace p C D 0 => B (K, 0)
  let T : JetKernelTreeFlowSpace p C D 0 →L[ℂ] JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j :=
    (ContinuousLinearMap.id ℂ _).prod 0
  have hderiv (K : JetKernelTreeFlowSpace p C D 0)
      (hK : K ∈ closedBall 0 (3 * C.cS * C.ε₀)) :
      HasFDerivAt f (fderiv ℂ f K) K ∧
        ‖fderiv ℂ f K‖ ≤ C.calculusBetaConstant * jetFlowDecay ^ j := by
    have hKn : ‖K‖ ≤ 3 * C.cS * C.ε₀ := by simpa using hK
    have hB := (jetKernelFiniteHistoryBetaMap_analyticAt_admissible C bounds g D H j S hd htrim hread
      K hKn hlocal hζ).differentiableAt.hasFDerivAt
    have hin : HasFDerivAt (fun J : JetKernelTreeFlowSpace p C D 0 => (J, (0 : Fin (j + 1) → JetFlowLocalVector × ℂ))) T K :=
      (hasFDerivAt_id K).prodMk (hasFDerivAt_const _ K)
    have hf := hB.comp K hin
    refine ⟨hf.differentiableAt.hasFDerivAt, ?_⟩
    change ‖fderiv ℂ (B ∘ fun J : JetKernelTreeFlowSpace p C D 0 => (J, (0 : Fin (j + 1) → JetFlowLocalVector × ℂ))) K‖ ≤ _
    rw [hf.fderiv]
    have hb0 : 0 ≤ C.calculusBetaConstant * jetFlowDecay ^ j :=
      mul_nonneg (jetFlowConstants_calculusBetaConstant_nonneg C) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    apply ContinuousLinearMap.opNorm_le_bound _ hb0
    intro w
    exact jetKernelFiniteHistoryBetaMap_fderiv_initial_bound C bounds g D H j S hd htrim hread K hKn hlocal hζ w
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun K hK => (hderiv K hK).1.hasFDerivWithinAt)
    (fun K hK => (hderiv K hK).2)
    (convex_closedBall (0 : JetKernelTreeFlowSpace p C D 0) (3 * C.cS * C.ε₀))
    (by simpa using hv) (by simpa using hu)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryBetaMap_initial_difference_closed`

```lean
theorem jetKernelFiniteHistoryBetaMap_initial_difference_closed
 (u v: JetKernelTreeFlowSpace p C D 0)
 (hu: ‖u‖ ≤ 3 * C.cS * C.ε₀) (hv: ‖v‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 ‖jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread (u, 0) -
 jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread (v, 0)‖ ≤
 (C.calculusBetaConstant * jetFlowDecay ^ j) * ‖u - v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
