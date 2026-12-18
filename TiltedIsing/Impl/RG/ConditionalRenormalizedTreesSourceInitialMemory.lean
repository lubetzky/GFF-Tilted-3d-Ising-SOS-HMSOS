-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.RG.JetKernelTreeInitialSubfamily

/-! # The initial-endpoint short-memory clause on source classes

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The fixed recursive index implements
the Gaussian cumulants, with all flavor words summed inside each term.
The sampler supplies the trimmed representative at each contracted vertex.
-/

public section
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Representative-independent root size: infimum of the dimensionless
weighted kernel size over representatives of the same physical action. -/
@[expose] noncomputable def SourceRGAction.rootSize
    {D : AdaptedInfraredCutoffData} {j : ℕ} (κ ρ : ℝ)
    (V : SourceRGAction D j) : ENNReal :=
  ⨅ K : {K : JetKernel D.shell.p // Quotient.mk (sourceRGActionSetoid D j) K = V},
    K.val.normAt κ ρ (infraredScale D.shell j)

/-- Each representative bounds the size of its physical root class. -/
theorem sourceRGAction_rootSize_le_representative
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ) (K : JetKernel D.shell.p) :
    SourceRGAction.rootSize (D := D) (j := j) κ ρ (Quotient.mk (sourceRGActionSetoid D j) K) ≤
      K.normAt κ ρ (infraredScale D.shell j) := by
  unfold SourceRGAction.rootSize
  let I := {L : JetKernel D.shell.p //
      Quotient.mk (sourceRGActionSetoid D j) L = Quotient.mk (sourceRGActionSetoid D j) K}
  let f (L : I) := L.val.normAt κ ρ (infraredScale D.shell j)
  exact iInf_le f (⟨K, rfl⟩ : I)

/-- Signed terms of the source irrelevant interaction, with the sampled
trim at the initial scale and at each contracted root. -/
@[expose] noncomputable def sourceRGIrrelevantTree
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) :
    (j : ℕ) → JetKernelTreePositiveIndex (sourceRGIntegration D shells) Unit j →
      JetKernel D.shell.p :=
  sourceRGSampledIrrelevantTree D shells H V₀

/-- The positive sum over root classes with at least one initial
remainder (Theorem 5.17 [`thm:conditional-renormalized-trees`]). The terminal scale and initial representative
are explicit; the norm constant and allowed histories are scoped by
the renormalized-tree bridge. -/
@[expose] noncomputable def ConditionalRenormalizedTreesInitialMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C δ : ℝ) (j : ℕ) : Prop :=
  let G := sourceRGIntegration D shells
  (∑' t : {t : JetKernelTreePositiveIndex G Unit j // JetKernelTreeHasInitial G Unit j t},
    SourceRGAction.rootSize (D := D) (j := j) κ ρ
      (Quotient.mk (sourceRGActionSetoid D j) (sourceRGIrrelevantTree D shells H V₀ j t.val))) ≤
  ENNReal.ofReal (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j))

end TiltedIsing.Impl.RG

/-!
## Statements

### `ConditionalRenormalizedTreesInitialMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesInitialMemoryStatement
 (D: AdaptedInfraredCutoffData) (shells: SourceRGNormalizedShells)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
 (κ ρ C δ : ℝ) (j: ℕ): Prop :=
 let G := sourceRGIntegration D shells
 (∑' t: {t: JetKernelTreePositiveIndex G Unit j // JetKernelTreeHasInitial G Unit j t},
 SourceRGAction.rootSize (D := D) (j := j) κ ρ
 (Quotient.mk (sourceRGActionSetoid D j) (sourceRGIrrelevantTree D shells H V₀ j t.val))) ≤
 ENNReal.ofReal (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j))
```

* The fixed initial remainder is the trim of the representative V₀.
* The sum ranges over the source Wick terms with an occurrence of that initial remainder.
* The root weight is dimensionless at scale j. The right side retains δ and the exponent ϑ.
* The surrounding bridge has to impose the standing smallness and choose C before the history and terminal scale.

-/
