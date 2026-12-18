-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements

/-! # The native-to-sampled input limit -/

@[expose] public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

/-- At depth `j`, the native torus input converges to the antiperiodization
of the sampled flow input on one coupling disc, under the same prefix guard
as the native restart estimates. `labelledNorm` is an explicit argument so
 can instantiate the derivative-labelled norm on the linear-source
sector; this definition does not choose an unlabelled norm. For the ordinary
sector, `sampledFlowInput` is instantiated by `JetKernelIntegration.flowInput`
with seed `packet7C3SampledOrdinarySeed G ν (1 + z)` and native history `H`.
The same definition also applies to the sector linear in one source, with its
own input carrier and antiperiodization map. -/
@[expose] def NativeSampledAt
    {Seed History Y : Type*} (I : Seed) (H : History)
    (X : ℝ → Type*) [∀ L, AddGroup (X L)]
    (labelledNorm : ∀ L, X L → ℝ)
    (antiperiodize : ∀ L, Y → X L)
    (nativeInput : Seed → History → ℂ → ℕ → (L : ℝ) → X L)
    (sampledFlowInput : Seed → History → ℂ → ℕ → Y)
    (quartic : Seed → History → ℂ → ℕ → ℂ) (R ε : ℝ) (j : ℕ) : Prop :=
  0 < R ∧ 0 < ε ∧
    ∀ g : ℂ, g ∈ ball (0 : ℂ) R →
      (∀ k ≤ j, ‖quartic I H g k‖ ≤ ε) →
        Tendsto (fun L : ℝ =>
          labelledNorm L
            (nativeInput I H g j L - antiperiodize L (sampledFlowInput I H g j)))
          atTop (𝓝 0)

end TiltedIsing.Impl.Reference
