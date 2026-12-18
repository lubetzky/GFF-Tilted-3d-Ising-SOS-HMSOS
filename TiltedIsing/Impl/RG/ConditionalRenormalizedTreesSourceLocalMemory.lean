-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceInitialMemory

/-! # Local endpoint marks on the source interaction classes

Theorem 5.17 [`thm:conditional-renormalized-trees`]. A mark replaces one local endpoint at its own scale
and is followed as a distinguished child in the subsequent cumulants.
The trim supplies the irrelevant representative at each contracted root.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Linear propagation of one distinguished source interaction through
the Wick expansion. Each sum index keeps the marked occurrence. -/
@[expose] noncomputable def sourceRGPropagateMark
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory)
    {I : ℕ → Type} (K : (h : ℕ) → I h → JetKernel D.shell.p)
    {J : Type} (M : J → JetKernel D.shell.p) (k : ℕ) :
    (n : ℕ) → JetKernelTreeMarkedIndex (sourceRGIntegration D shells) I J k n →
      JetKernel D.shell.p
  | 0 => M
  | n + 1 => fun t =>
    let h := n + k
    let G := sourceRGIntegration D shells
    letI sampling : JetSamplingKernel := jetF54SamplingKernel D
    let next := fun K : JetKernel D.shell.p => K.trim D.shell (h + 1)
    let M' := sourceRGPropagateMark D shells H K M k n
    match t with
    | Sum.inl j => (M' j).normalize (H.normalization h)
    | Sum.inr (Sum.inl dj) => next ((G.self h dj.1 (M' dj.2)).normalize (H.normalization h))
    | Sum.inr (Sum.inr dj) =>
      next (jetKernelTreeMarkedBranchingTerm G h (K h) M' (H.normalization h) dj)

/-- Local and irrelevant leaves of the source interaction at the current
scale, including the individual flavor and directional Taylor terms. -/
@[expose] noncomputable def sourceRGTreeInput
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (k : ℕ) :
    JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D shells) Unit k →
      JetKernel D.shell.p :=
  jetKernelTreeInputFamily (infraredScale D.shell k) (H.localCoefficients k)
    (sourceRGSampledIrrelevantTree D shells H V₀ k)

/-- The local mark starts at its own scale. A sole local endpoint
and its on-site self contraction have zero Taylor remainder. -/
@[expose] noncomputable def sourceRGLocalMarkedTree
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (k : ℕ) (M : JetLocalCoefficients) (n : ℕ) :=
  letI sampling : JetSamplingKernel := jetF54SamplingKernel D
  sourceRGPropagateMark D shells H (sourceRGTreeInput D shells H V₀)
    (fun t => (jetKernelTreeMarkedBranchingTerm (sourceRGIntegration D shells) k
      (sourceRGTreeInput D shells H V₀ k)
      (fun _ : Unit => JetKernel.localize D.shell.p (infraredScale D.shell k) M)
      (H.normalization k) t).trim D.shell (k + 1)) (k + 1) n

/-- The local insertion bound for a Taylor-subtracted root. The
positive mass of the other inputs is measured before summing their
signed contributions. The root index is k+1+n and the factor
2^(-ϑ n) is in the shell-integration index j=k+n. -/
@[expose] noncomputable def ConditionalRenormalizedTreesLocalMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C : ℝ) (k n : ℕ) (M : JetLocalCoefficients) : Prop :=
  let size := fun (h : ℕ) (K : JetKernel D.shell.p) =>
    SourceRGAction.rootSize (D := D) (j := h) κ ρ (Quotient.mk (sourceRGActionSetoid D h) K)
  let marked := JetKernel.localize D.shell.p (infraredScale D.shell k) M
  let activity := ∑' t, size k (sourceRGTreeInput D shells H V₀ k t)
  (∑' t, size (k + 1 + n) (sourceRGLocalMarkedTree D shells H V₀ k M n t)) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-shortMemoryExponent * n)) * size k marked * activity

end TiltedIsing.Impl.RG

/-!
## Statement, local mark in Theorem 5.17 [`thm:conditional-renormalized-trees`]

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesLocalMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C : ℝ) (k n : ℕ) (M : JetLocalCoefficients) : Prop :=
  let size := fun (h : ℕ) (K : JetKernel D.shell.p) =>
    SourceRGAction.rootSize (D := D) (j := h) κ ρ (Quotient.mk (sourceRGActionSetoid D h) K)
  let marked := JetKernel.localize D.shell.p (infraredScale D.shell k) M
  let activity := ∑' t, size k (sourceRGTreeInput D shells H V₀ k t)
  (∑' t, size (k + 1 + n) (sourceRGLocalMarkedTree D shells H V₀ k M n t)) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-shortMemoryExponent * n)) * size k marked * activity
```

* The perturbation replaces one local endpoint of absolute scale k.
* The sum is over the marked Taylor-subtracted root terms on scale k+1+n.
* The positive input activity is evaluated at k and uses the same
  dimensional norm as the marked insertion.
* The factor of memory is measured over n=j−k shell steps.
* This clause concerns irrelevant roots. Beta-root and propagator
  marks and their parameter derivatives require separate clauses.
-/
