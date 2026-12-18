-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientFiberSummability
public import TiltedIsing.Impl.Tetris.QuotientInjectivityNode

@[expose] public section

open Filter Topology

namespace TiltedIsing.Impl.Tetris

/-- The normalized actual quotient fiber restricted to the source cutoff has the omitted-mass
total-variation error, and this error tends to zero (the proof of Lemma 2.15 [`lem:quotient-one-step`];
 identifies the source weight parameter with `β`).

```lean
theorem quotientOneStep_truncation_tv_node:
 ∃ β₀ : ℝ, ∀ (β : ℝ) (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q), β₀ ≤ β →
 (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
 ((quotientOneStepFiber_cutoffs Q h).sets J) =
 quotientOmittedMass (quotientFiberBoltzmannWeight β Q h)
 ((quotientOneStepFiber_cutoffs Q h).sets J)) ∧
 Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
 ((quotientOneStepFiber_cutoffs Q h).sets J)) atTop (𝓝 0)
```
* `Q` and `h` give the finite transverse quotient and prescribed offset-periodic reference.
* `β₀ ≤ β` is the sufficiently-large inverse-temperature condition from the source.
* The first clause identifies total variation with omitted unrestricted mass at each cutoff `J`.
* The second clause is convergence of the normalized truncated laws in total variation.
-/
theorem quotientOneStep_truncation_tv_node :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q), β₀ ≤ β →
      (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
          ((quotientOneStepFiber_cutoffs Q h).sets J) =
        quotientOmittedMass (quotientFiberBoltzmannWeight β Q h)
          ((quotientOneStepFiber_cutoffs Q h).sets J)) ∧
      Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J)) atTop (𝓝 0) := by
  obtain ⟨β₀, hsummable⟩ := quotientFiberBoltzmannWeight_summable
  refine ⟨β₀, ?_⟩
  intro β Q h hβ
  exact quotientFiber_actual_truncation_tv β Q h (hsummable β Q h hβ)

end TiltedIsing.Impl.Tetris

end
