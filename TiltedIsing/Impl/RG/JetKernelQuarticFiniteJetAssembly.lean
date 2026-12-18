-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticFiniteJetAssembly
public import TiltedIsing.Impl.RG.JetKernelQuarticTaylorPairing
public import TiltedIsing.Impl.RG.JetKernelOrderedAnchorPairing
import Mathlib.Tactic

/-! # Finite derivative-word assembly of the actual quartic coefficient

The six coordinate telescope rows occur exactly
once. All flavor words, including repeated labels, remain in this
ordered identity; the exterior diagonal identity handles Pauli later.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The exact six-row finite jet sum of the constructed quartic
coefficient against an arbitrary function of the output derivative word. -/
theorem JetKernel.quarticTrimCoefficient_finite_jet_sum
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (α : Fin 4 → Fin 4) (x : RGAnchoredPositionTuple 3)
    (F : (Fin 4 → JetMultiIndex) → ℂ) :
    (∑ a : Fin 4 → JetMultiIndex,
      K.quarticTrimCoefficient D k (fun i => (α i, a i)) x.val * F a) =
      ∑ j : Fin 3, ∑ e : Fin 2,
        jetQuarticTaylorTerm (fun z => K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val)
          D k j e x * F (jetQuarticTaylorWord j e) := by
  simp only [JetKernel.quarticTrimCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have he (a : Fin 4 → JetMultiIndex) :
      (∀ i, a i = if i = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero) ↔
        a = jetQuarticTaylorWord j e := by
    exact funext_iff.symm
  simp_rw [he, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.quarticTrimCoefficient_finite_jet_sum`

```lean
theorem JetKernel.quarticTrimCoefficient_finite_jet_sum
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ)
 (α : Fin 4 → Fin 4) (x: RGAnchoredPositionTuple 3)
 (F: (Fin 4 → JetMultiIndex) → ℂ):
 (∑ a: Fin 4 → JetMultiIndex,
 K.quarticTrimCoefficient D k (fun i => (α i, a i)) x.val * F a) =
 ∑ j: Fin 3, ∑ e: Fin 2,
 jetQuarticTaylorTerm (fun z => K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val)
 D k j e x * F (jetQuarticTaylorWord j e)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
