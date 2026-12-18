-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePhysicalTranslation
public import TiltedIsing.Impl.RG.JetKernelTreeMaskedTsum
import Mathlib.Tactic

/-!
# Infinite multilinearity of the physical canonical vertex
 This is an equality of the
actual full alternating jet kernels, with each ordered child tuple
counted once. Every external permutation and the exact input/output
factorials are retained. No multilinearity law is a premise.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The physical canonical vertex distributes over independent normal
child families on the entire kernel carrier. -/
theorem jetKernelTreePhysical_oneStepColorContraction_tsum
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepColorContraction g (r + 1) d (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin (r + 1)) → I i =>
        JetKernel.oneStepColorContraction g (r + 1) d (fun i => K i (t i))) := by
  apply jetKernelTreeMaskedContraction_tsum_of_ordered_series g d.family d.nonconstant
    (fun i => (d.length i).symm ▸ d.even i) d.mask I K
  intro α x
  exact jetKernelTreePhysical_normalizedContraction_tsum d g A B κ ρ s c₁ cΓ
    hρ hκ hs hc₁ hcΓ hg hA hB hgs hgl I K hK α x

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePhysical_oneStepColorContraction_tsum`

```lean
theorem jetKernelTreePhysical_oneStepColorContraction_tsum
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    JetKernel.oneStepColorContraction g (r + 1) d (fun i => JetKernel.tsum (K i)) =
      JetKernel.tsum (fun t : (i : Fin (r + 1)) → I i =>
        JetKernel.oneStepColorContraction g (r + 1) d (fun i => K i (t i)))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
