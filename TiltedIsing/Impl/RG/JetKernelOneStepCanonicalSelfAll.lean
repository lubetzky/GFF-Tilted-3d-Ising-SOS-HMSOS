-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelfEstimate
import Mathlib.Tactic

/-! # Contracted one-input estimates for all algebraic inputs

 The finite primitive estimate and the positive coefficient
also cover an infinite original input norm in ENNReal.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual contracted one-input clause for all original kernels. -/
theorem jetKernelOneStep_canonical_self_estimate
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : JetKernelOneStepPairingData p) (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (V : JetKernel p) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) *
        V.normAt κ ρ s := by
  by_cases hV : V.FiniteAt κ ρ s
  · exact jetKernelOneStep_canonical_self_estimate_of_finite g A B κ ρ s c₁ cΓ ε ζ
      hρ hκ hs hc₁ hcΓ hε hζ hreserve hg hA hB hgs hgl V hV
  · have htop : V.normAt κ ρ s = ⊤ := eq_top_iff.mpr (le_of_not_gt hV)
    have hCs : 0 < jetKernelOneStepSelfConstant := by
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      linarith
    have hC : ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) ≠ 0 := by
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      positivity
    rw [htop, ENNReal.mul_top hC]
    exact le_top

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_canonical_self_estimate`

```lean
theorem jetKernelOneStep_canonical_self_estimate
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (g: JetKernelOneStepPairingData p) (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (V: JetKernel p):
 (∑' z: JetKernelOneStepCanonicalSelfIndex,
 ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) *
 V.normAt κ ρ s
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
