-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeVertexTsum
public import TiltedIsing.Impl.RG.JetKernelOneStepNormEstimateAssembly
import Mathlib.Tactic

/-!
# Primitive shell data for the signed tree induction

(G1)–(G2). This record bundles only the original
shell/Gram hypotheses, with explicit constants. It contains no norm
estimate on contractions, summation law or flow identity.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- A Gram realization and the differentiated shell bounds at one
fixed scale. The degree reserve is deliberately not part of this data. -/
structure JetKernelTreeShellControl {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ s c₁ cΓ : ℝ) where
  gramSpace : Type
  [normedGroup : NormedAddCommGroup gramSpace]
  [innerSpace : InnerProductSpace ℂ gramSpace]
  left : JetLeg × (ℤ × ℤ) → gramSpace
  right : JetLeg × (ℤ × ℤ) → gramSpace
  kappa_nonneg : 0 ≤ κ
  scale_pos : 0 < s
  line_pos : 0 < c₁
  gram_pos : 0 < cΓ
  gram : ∀ l m, g.value l m = ⟪left l, right m⟫_ℂ
  left_bound : ∀ l, ‖left l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order
  right_bound : ∀ l, ‖right l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order
  line_summable : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
    jetKernelOneStepLineWeight κ s x)
  line_bound : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
    c₁ * s ^ (l.2.order + m.2.order) / s

/-- The estimate follows from the primitive data, rather than becoming a
field of the shell control. -/
theorem JetKernelTreeShellControl.oneStepEstimate
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (ρ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hε : ε ≤ 1 / 96) :
    JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ jetKernelOneStepSelfConstant ε ζ
      JetKernelOneStepColorDatum JetKernelOneStepCanonicalSelfIndex
      (JetKernel.oneStepColorContraction g) (JetKernel.oneStepCanonicalSelf g) := by
  letI := S.normedGroup
  letI := S.innerSpace
  exact jetKernelOneStep_oneStepNormEstimate g S.left S.right κ ρ s c₁ cΓ ε ζ
    hρ S.kappa_nonneg S.scale_pos S.line_pos S.gram_pos hε S.gram S.left_bound S.right_bound
    S.line_summable S.line_bound

/-- Infinite multilinearity is proved from the primitive data, not
assumed in the shell control. -/
theorem JetKernelTreeShellControl.vertex_tsum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (I : Fin (r + 1) → Type*)
    (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepColorContraction g (r + 1) d (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin (r + 1)) → I i =>
        JetKernel.oneStepColorContraction g (r + 1) d (fun i => K i (t i))) := by
  letI := S.normedGroup
  letI := S.innerSpace
  exact jetKernelTreePhysical_oneStepColorContraction_tsum d g S.left S.right κ ρ s c₁ cΓ
    hρ S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos S.gram S.left_bound S.right_bound
    S.line_summable S.line_bound I K hK

/-- The contracted one-child map distributes over its normal child
family with no artificial index of functions on a singleton. -/
theorem JetKernelTreeShellControl.self_tsum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    (z : JetKernelOneStepCanonicalSelfIndex) {I : Type*} (K : I → JetKernel p)
    (hK : (∑' t, (K t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepCanonicalSelf g z (JetKernel.tsum K) =
      JetKernel.tsum (fun i => JetKernel.oneStepCanonicalSelf g z (K i)) := by
  have ht := S.vertex_tsum ρ hρ z.datum (fun _ => I) (fun _ => K) (fun _ => hK)
  change JetKernel.oneStepCanonicalSelf g z (JetKernel.tsum K) = _ at ht
  rw [ht]
  apply JetKernel.ext_value
  funext n a x
  calc
    _ = ∑' t : Fin 1 → I, (JetKernel.oneStepCanonicalSelf g z (K (t 0))).value n a x := by
      apply tsum_congr
      intro t
      congr 1
    _ = _ := (Equiv.funUnique (Fin 1) I).tsum_eq
      (fun i => (JetKernel.oneStepCanonicalSelf g z (K i)).value n a x)

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `JetKernelTreeShellControl.oneStepEstimate`

```lean
theorem JetKernelTreeShellControl.oneStepEstimate
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (ρ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hε : ε ≤ 1 / 96) :
    JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ jetKernelOneStepSelfConstant ε ζ
      JetKernelOneStepColorDatum JetKernelOneStepCanonicalSelfIndex
      (JetKernel.oneStepColorContraction g) (JetKernel.oneStepCanonicalSelf g)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `JetKernelTreeShellControl.vertex_tsum`

```lean
theorem JetKernelTreeShellControl.vertex_tsum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (I : Fin (r + 1) → Type*)
    (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepColorContraction g (r + 1) d (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin (r + 1)) → I i =>
        JetKernel.oneStepColorContraction g (r + 1) d (fun i => K i (t i)))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `JetKernelTreeShellControl.self_tsum`

```lean
theorem JetKernelTreeShellControl.self_tsum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    (z : JetKernelOneStepCanonicalSelfIndex) {I : Type*} (K : I → JetKernel p)
    (hK : (∑' t, (K t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepCanonicalSelf g z (JetKernel.tsum K) =
      JetKernel.tsum (fun i => JetKernel.oneStepCanonicalSelf g z (K i))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
