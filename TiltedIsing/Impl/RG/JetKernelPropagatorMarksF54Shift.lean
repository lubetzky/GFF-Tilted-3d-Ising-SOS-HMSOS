-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShift
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements

/-! # Restarting the recursion at an arbitrary scale
 The restart uses the very same enlarged
plateau at each absolute scale, including the first trim after restart.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The enlargement factor remains fixed when the dyadic origin moves. -/
theorem jetF54SamplingKernel_shift (A : AdaptedInfraredCutoffData)
    (D : InfraredShellData) (k n : ℕ) :
    (jetF54SamplingKernel A).kernel (jetPropagatorMarkShiftShell D k) n =
      (jetF54SamplingKernel A).kernel D (k + n) := by
  change shellInverseFourierInterpolation (jetCircularSamplingCutoff
      (max 1 ‖jetAdaptedMomentumInverse A‖ * (2 * infraredScale (jetPropagatorMarkShiftShell D k) n))) =
    shellInverseFourierInterpolation (jetCircularSamplingCutoff
      (max 1 ‖jetAdaptedMomentumInverse A‖ * (2 * infraredScale D (k + n))))
  rw [jetPropagatorMarkShiftShell_scale]

set_option backward.isDefEq.respectTransparency false in
/-- The suffix of the sampled independently initialized recursion is
the sampled recursion restarted from the kernel at the chosen scale. -/
theorem jetFlowFromWithSampling_f54_restart
    {p : Fin 2 → ℝ × ℝ} (A : AdaptedInfraredCutoffData)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel A
    jetFlowFromWithSampling (jetKernelCanonicalIntegration (fun i => g (k+i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
      (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I k) n =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I (k+n) := by
  letI : JetSamplingKernel := jetF54SamplingKernel A
  induction n with
  | zero => simp only [Nat.add_zero, jetFlowFromWithSampling]
  | succ n ih =>
    have ht (K : JetKernel p) :
        K.trim (jetPropagatorMarkShiftShell D k) (n + 1) = K.trim D (k + (n + 1)) :=
      jetPropagatorMarkShiftShell_trim_of_kernel K D k (n + 1)
        (jetF54SamplingKernel_shift A D k (n + 1))
    simp only [Nat.add_succ, jetFlowFromWithSampling]
    rw [ih]
    simp only [jetPropagatorMarkShiftShell_scale, jetPropagatorMarkShift_integration,
      jetPropagatorMarkShiftHistory, ht, Nat.add_zero, Nat.add_succ]
    rfl

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `jetF54SamplingKernel_shift`

```lean
theorem jetF54SamplingKernel_shift (A : AdaptedInfraredCutoffData)
    (D : InfraredShellData) (k n : ℕ) :
    (jetF54SamplingKernel A).kernel (jetPropagatorMarkShiftShell D k) n =
      (jetF54SamplingKernel A).kernel D (k + n)
```

The fixed enlargement is chosen from `A`. Both shell indices name the same absolute scale.

### `jetFlowFromWithSampling_f54_restart`

```lean
theorem jetFlowFromWithSampling_f54_restart
    {p : Fin 2 → ℝ × ℝ} (A : AdaptedInfraredCutoffData)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (I : JetKernel p) (k n : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel A
    jetFlowFromWithSampling (jetKernelCanonicalIntegration (fun i => g (k+i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
      (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I k) n =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I (k+n)
```

The first `k` steps define the restart input. The restarted flow then takes `n` steps with the same sampled trim and history.
-/
