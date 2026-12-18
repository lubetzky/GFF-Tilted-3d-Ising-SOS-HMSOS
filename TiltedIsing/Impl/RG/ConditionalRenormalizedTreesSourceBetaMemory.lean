-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceLocalMemory
public import TiltedIsing.Impl.RG.JetKernelTreeMarkedReadout
public import TiltedIsing.Impl.RG.JetKernelTreeRootReadout
public import TiltedIsing.Impl.RG.JetKernelFlowStatements

/-! # Marked initial and local endpoints at beta roots, Theorem 5.17 [`thm:conditional-renormalized-trees`] -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The contracted terms before root Taylor subtraction, in output
normalization. Their local readout is the generated beta contribution. -/
@[expose] noncomputable def sourceRGBetaTree
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) :=
  jetKernelTreeContractedRootTerm (sourceRGIntegration D shells) j
    (sourceRGTreeInput D shells H V₀ j) (H.normalization j)

/-- Whether an input label at the beta root denotes an initial-containing
irrelevant child. The local endpoints at this scale contribute no R₀. -/
@[expose] def sourceRGBetaInputHasInitial
    {D : AdaptedInfraredCutoffData} (shells : SourceRGNormalizedShells) (j : ℕ) :
    JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D shells) Unit j →
      Prop :=
  Sum.elim (fun _ => False) (JetKernelTreeHasInitial (sourceRGIntegration D shells) Unit j)

/-- Sum of individual beta-root readouts for terms with at least one R₀
endpoint. The zero-momentum readout is in output units at j+1. -/
@[expose] noncomputable def ConditionalRenormalizedTreesInitialBetaMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (C δ : ℝ) (j : ℕ) : Prop :=
  let G := sourceRGIntegration D shells
  let I := JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j
  let hasInitial : JetKernelTreeContractedRootIndex G j I → Prop :=
    Sum.elim (fun p => sourceRGBetaInputHasInitial shells j p.2)
      (fun p => ∃ i, sourceRGBetaInputHasInitial shells j (p.2.2 i))
  (∑' t : {t // hasInitial t},
    ENNReal.ofReal ‖jetFlowLocalEncode
      ((sourceRGBetaTree D shells H V₀ j t.val).localReadout (infraredScale D.shell (j + 1)))‖) ≤
    ENNReal.ofReal (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j))

/-- At the marked scale the marked local endpoint is inserted directly
at the untrimmed root, including a possible self contraction. -/
@[expose] noncomputable def sourceRGLocalBetaRootAt
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (k : ℕ) (M : JetLocalCoefficients) :=
  jetKernelTreeMarkedRootTerm (sourceRGIntegration D shells) k
    (sourceRGTreeInput D shells H V₀ k)
    (fun _ : Unit => JetKernel.localize D.shell.p (infraredScale D.shell k) M)
    (H.normalization k)

/-- At a later root the marked child is the preceding Taylor-subtracted
marked interaction, and the final root is left untrimmed. -/
@[expose] noncomputable def sourceRGLocalBetaRootAfter
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (k : ℕ) (M : JetLocalCoefficients) (n : ℕ) :=
  jetKernelTreeMarkedRootTerm (sourceRGIntegration D shells) (k + 1 + n)
    (sourceRGTreeInput D shells H V₀ (k + 1 + n))
    (sourceRGLocalMarkedTree D shells H V₀ k M n) (H.normalization (k + 1 + n))

/-- Local-endpoint beta-root short memory. A self contraction at the
marked scale needs no other endpoint. At later scales its contribution
has already passed through the Taylor subtraction. -/
@[expose] noncomputable def ConditionalRenormalizedTreesLocalBetaMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C : ℝ) (k j : ℕ) (M : JetLocalCoefficients) : Prop :=
  let size := fun (K : JetKernel D.shell.p) =>
    SourceRGAction.rootSize (D := D) (j := k) κ ρ (Quotient.mk (sourceRGActionSetoid D k) K)
  let mass := size (JetKernel.localize D.shell.p (infraredScale D.shell k) M)
  let activity := ∑' t, size (sourceRGTreeInput D shells H V₀ k t)
  let read := fun h (K : JetKernel D.shell.p) =>
    ENNReal.ofReal ‖jetFlowLocalEncode (K.localReadout (infraredScale D.shell (h + 1)))‖
  (∑' t, read k (sourceRGLocalBetaRootAt D shells H V₀ k M t)) ≤
    ENNReal.ofReal C * mass * (1 + activity) ∧
  ∀ n : ℕ, k + 1 + n ≤ j → (∑' t, read (k + 1 + n) (sourceRGLocalBetaRootAfter D shells H V₀ k M n t)) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-shortMemoryExponent * (n + 1))) * mass * activity

end TiltedIsing.Impl.RG

/-!
## Statements

### `ConditionalRenormalizedTreesInitialBetaMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesInitialBetaMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (C δ : ℝ) (j : ℕ) : Prop :=
  let G := sourceRGIntegration D shells
  let I := JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j
  let hasInitial : JetKernelTreeContractedRootIndex G j I → Prop :=
    Sum.elim (fun p => sourceRGBetaInputHasInitial shells j p.2)
      (fun p => ∃ i, sourceRGBetaInputHasInitial shells j (p.2.2 i))
  (∑' t : {t // hasInitial t},
    ENNReal.ofReal ‖jetFlowLocalEncode
      ((sourceRGBetaTree D shells H V₀ j t.val).localReadout (infraredScale D.shell (j + 1)))‖) ≤
    ENNReal.ofReal (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j))
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Each root has an initial remainder among its descendants, the root readout is in output units, and the bound on the dimensionless readout decays from scale zero.

### `ConditionalRenormalizedTreesLocalBetaMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesLocalBetaMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C : ℝ) (k j : ℕ) (M : JetLocalCoefficients) : Prop :=
  let size := fun (K : JetKernel D.shell.p) =>
    SourceRGAction.rootSize (D := D) (j := k) κ ρ (Quotient.mk (sourceRGActionSetoid D k) K)
  let mass := size (JetKernel.localize D.shell.p (infraredScale D.shell k) M)
  let activity := ∑' t, size (sourceRGTreeInput D shells H V₀ k t)
  let read := fun h (K : JetKernel D.shell.p) =>
    ENNReal.ofReal ‖jetFlowLocalEncode (K.localReadout (infraredScale D.shell (h + 1)))‖
  (∑' t, read k (sourceRGLocalBetaRootAt D shells H V₀ k M t)) ≤
    ENNReal.ofReal C * mass * (1 + activity) ∧
  ∀ n : ℕ, k + 1 + n ≤ j → (∑' t, read (k + 1 + n) (sourceRGLocalBetaRootAfter D shells H V₀ k M n t)) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-shortMemoryExponent * (n + 1))) * mass * activity
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The marked local insertion has absolute scale k and remaining roots run only through the available history j. The direct self contraction uses no other endpoint, and later terms pass through the Taylor-subtracted interaction.

-/
