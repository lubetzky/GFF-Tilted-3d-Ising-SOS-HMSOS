-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeDatumSum
public import TiltedIsing.Impl.RG.JetKernelTrimBound
public import TiltedIsing.Impl.RG.JetKernelSeries
import Mathlib.Tactic

/-!
# Trimming the datum and child sums

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The constant is selected before the shell, scale, family and its index type.
These are assembly helpers, not a flow/tree identification theorem.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The trimming estimate applied to every member of an arbitrary tree family, before
summing. No finiteness or signed-sum interchange is needed for this
positive estimate. The same constant serves all selected subfamilies. -/
theorem jetKernelTree_trimmed_sum_le :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ CR : ENNReal, CR < ⊤ ∧
        ∀ (D : InfraredShellData) (h : ℕ), JetSamplingKernel.Valid D (h + 1) →
          ∀ (ρ : ℝ) (p : Fin 2 → ℝ × ℝ) (I : Type*) (K : I → JetKernel p),
            (∑' i, ((K i).trim D (h + 1)).normAt κ ρ (infraredScale D (h + 1))) ≤
              CR * ∑' i, (K i).pretrimNorm κ ρ (infraredScale D h) := by
  obtain ⟨cS, c, _, hc, hb⟩ := JetKernel.trim_normAt_le
  refine ⟨c, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M1, M2, _, _, hm⟩ := hb κ hκ hκc
  refine ⟨ENNReal.ofReal (6 * cS * max M1 M2), ENNReal.ofReal_lt_top, ?_⟩
  intro D h hd ρ p I K
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => hm D h hd ρ p (K i))

/-- Exact branching coefficient after trimming each datum and child
choice. `hB` is the pointwise trimming conclusion, instantiated
with its one shared constant. This helper never assumes a tree bound. -/
theorem jetKernelTree_trimmed_branching_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (D : InfraredShellData) (h : ℕ) (CR : ENNReal)
    (hB : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤ CR * K.pretrimNorm κ ρ s)
    (r : ℕ) (hr : 2 ≤ r) (I : Fin r → Type*)
    (V : (i : Fin r) → I i → JetKernel p) :
    (∑' a : A r, ∑' t : (i : Fin r) → I i,
      ((((C r a (fun i => V i (t i))).smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).trim
        D (h + 1)).normAt κ ρ (s / 2)) ≤
      CR * (ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ))) *
        (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
          ∏ i, ∑' t : I i, (V i t).normAt κ ρ s) := by
  calc
    _ ≤ ∑' a : A r, ∑' t : (i : Fin r) → I i,
        CR * (((C r a (fun i => V i (t i))).smul
          ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun t => hB _))
    _ = CR * (∑' a : A r, ∑' t : (i : Fin r) → I i,
        (((C r a (fun i => V i (t i))).smul
          ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right
      (jetKernelTree_branching_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
        A J C S hA hζ hreserve r hr I V) CR

/-- The contracted one-child family retains its exact coefficient
after trimming. The index type still excludes the no-contraction carry. -/
theorem jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (D : InfraredShellData) (h : ℕ) (CR : ENNReal)
    (hB : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤ CR * K.pretrimNorm κ ρ s)
    {I : Type*} (V : I → JetKernel p) :
    (∑' a : J, ∑' t : I,
      (((S a (V t)).normalize ζ).trim D (h + 1)).normAt κ ρ (s / 2)) ≤
      CR * (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) *
        ∑' t : I, (V t).normAt κ ρ s) := by
  calc
    _ ≤ ∑' a : J, ∑' t : I,
        CR * ((S a (V t)).normalize ζ).pretrimNorm κ ρ s :=
      ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun t => hB _))
    _ = CR * (∑' a : J, ∑' t : I,
        ((S a (V t)).normalize ζ).pretrimNorm κ ρ s) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right
      (jetKernelTree_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
        A J C S hA hζ hreserve V) CR

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetKernelTree_trimmed_sum_le`

```lean
theorem jetKernelTree_trimmed_sum_le :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ CR : ENNReal, CR < ⊤ ∧
        ∀ (D : InfraredShellData) (h : ℕ), JetSamplingKernel.Valid D (h + 1) →
          ∀ (ρ : ℝ) (p : Fin 2 → ℝ × ℝ) (I : Type*) (K : I → JetKernel p),
            (∑' i, ((K i).trim D (h + 1)).normAt κ ρ (infraredScale D (h + 1))) ≤
              CR * ∑' i, (K i).pretrimNorm κ ρ (infraredScale D h)
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

### `jetKernelTree_trimmed_branching_sum_of_oneStepNormEstimate`

```lean
theorem jetKernelTree_trimmed_branching_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (D : InfraredShellData) (h : ℕ) (CR : ENNReal)
    (hB : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤ CR * K.pretrimNorm κ ρ s)
    (r : ℕ) (hr : 2 ≤ r) (I : Fin r → Type*)
    (V : (i : Fin r) → I i → JetKernel p) :
    (∑' a : A r, ∑' t : (i : Fin r) → I i,
      ((((C r a (fun i => V i (t i))).smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).trim
        D (h + 1)).normAt κ ρ (s / 2)) ≤
      CR * (ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ))) *
        (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
          ∏ i, ∑' t : I i, (V i t).normAt κ ρ s)
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

### `jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate`

```lean
theorem jetKernelTree_trimmed_self_sum_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ A J C S)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (D : InfraredShellData) (h : ℕ) (CR : ENNReal)
    (hB : ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤ CR * K.pretrimNorm κ ρ s)
    {I : Type*} (V : I → JetKernel p) :
    (∑' a : J, ∑' t : I,
      (((S a (V t)).normalize ζ).trim D (h + 1)).normAt κ ρ (s / 2)) ≤
      CR * (ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) *
        ∑' t : I, (V t).normAt κ ρ s)
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

-/
