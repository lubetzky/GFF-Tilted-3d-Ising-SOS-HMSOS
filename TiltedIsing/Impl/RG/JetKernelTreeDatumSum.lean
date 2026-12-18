-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepEstimateInterface
public import TiltedIsing.Impl.RG.JetKernelCarry
public import TiltedIsing.Impl.Tetris.CompatibleFamily
import Mathlib.Tactic

/-!
# Summing independent child trees before the scalar recursion

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The child index types may be infinite and may differ from slot to slot.
Thus one slot can consist of marked trees or initial-leaf trees. All
interchanges take place in `ENNReal`, before any assertion about an
infinite signed kernel sum.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- `hA` is the exact datum-summed estimate, `hζ` and
`hreserve` are its numerical hypotheses, and `V i` is any family of
child kernels in slot `i`. The conclusion sums every ordered child
choice and every datum, retaining the exact branching factorial and
normalization. Different slot families permit an actual marked slot.
This is a helper, not an assertion that a flow has
already been identified with its tree expansion. -/
theorem jetKernelTree_branching_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (r : ℕ) (hr : 2 ≤ r) (I : Fin r → Type*)
    (V : (i : Fin r) → I i → JetKernel p) :
    (∑' a : A r, ∑' t : (i : Fin r) → I i,
      (((C r a (fun i => V i (t i))).smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm
        κ ρ s) ≤
      ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ))) *
        (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
          ∏ i, ∑' t : I i, (V i t).normAt κ ρ s := by
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' t : (i : Fin r) → I i,
        ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ))) *
          (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
            ∏ i, (V i (t i)).normAt κ ρ s :=
      ENNReal.tsum_le_tsum (fun t => (hA hζ hreserve).1 r hr (fun i => V i (t i)))
    _ = _ := by
      rw [ENNReal.tsum_mul_left,
        TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod r I
          (fun i t => (V i t).normAt κ ρ s)]

/-- A one-input child family is summed over both the
child tree and the contracted datum. The output bound is the exact
self-contraction coefficient times the total child mass. The carry
is excluded by the meaning of `J`. -/
theorem jetKernelTree_self_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type*} (V : I → JetKernel p) :
    (∑' a : J, ∑' t : I, ((S a (V t)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) *
        ∑' t : I, (V t).normAt κ ρ s := by
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun t => (hA hζ hreserve).2 (V t))

/-- Each child is irrelevant, and the normalization
ratio lies in the small-history disc. The carry contraction applies before summing
children, with no factor depending on the number or degree of trees.
The same statement applies to a marked or initial-leaf subfamily. -/
theorem jetKernelTree_carry_sum
    {p : Fin 2 → ℝ × ℝ} {I : Type*} (V : I → JetKernel p)
    (hV : ∀ t, (V t).IsIrrelevant) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    (∑' t, ((V t).normalize ζ).normAt κ ρ (s / 2)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
        ∑' t, (V t).normAt κ ρ s := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun t => (hV t).carry_bound ζ hζ κ ρ s hκ hρ hs)

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTree_branching_sum_of_oneStepNormEstimate`

```lean
theorem jetKernelTree_branching_sum_of_oneStepNormEstimate
 {p: Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
 (A: ℕ → Type*) (J: Type*)
 (C: (r: ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
 (S: J → JetKernel p → JetKernel p)
 (hA: JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
 (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (r: ℕ) (hr: 2 ≤ r) (I: Fin r → Type*)
 (V: (i: Fin r) → I i → JetKernel p):
 (∑' a: A r, ∑' t: (i: Fin r) → I i,
 (((C r a (fun i => V i (t i))).smul ((Nat.factorial r: ℂ)⁻¹)).normalize ζ).pretrimNorm
 κ ρ s) ≤
 ENNReal.ofReal ((4 / ((r: ℝ) * (r - 1 : ℕ))) *
 (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
 ∏ i, ∑' t: I i, (V i t).normAt κ ρ s
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetKernelTree_self_sum_of_oneStepNormEstimate`

```lean
theorem jetKernelTree_self_sum_of_oneStepNormEstimate
 {p: Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
 (A: ℕ → Type*) (J: Type*)
 (C: (r: ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
 (S: J → JetKernel p → JetKernel p)
 (hA: JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
 (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 {I: Type*} (V: I → JetKernel p):
 (∑' a: J, ∑' t: I, ((S a (V t)).normalize ζ).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) *
 ∑' t: I, (V t).normAt κ ρ s
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetKernelTree_carry_sum`

```lean
theorem jetKernelTree_carry_sum
 {p: Fin 2 → ℝ × ℝ} {I: Type*} (V: I → JetKernel p)
 (hV: ∀ t, (V t).IsIrrelevant) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
 (κ ρ s: ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs: 0 < s):
 (∑' t, ((V t).normalize ζ).normAt κ ρ (s / 2)) ≤
 ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
 ∑' t, (V t).normAt κ ρ s
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.
-/
