-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Shell bounds for complex propagator perturbations

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`].
These are primitive input estimates, before kernel norms are taken.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A linear combination of two physical pairings still has the
primitive translation, colour and momentum laws. -/
@[expose] noncomputable def JetKernelOneStepPairingData.perturb
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p) (θ : ℂ) :
    JetKernelOneStepPairingData p where
  value l m := g.value l m + θ * δg.value l m
  translate t l m := by rw [g.translate, δg.translate]
  color l m h := by
    by_cases hg : g.value l m = 0
    · exact δg.color l m (fun hδ => h (by simp [hg, hδ]))
    · exact g.color l m hg
  momentum l m h := by
    by_cases hg : g.value l m = 0
    · exact δg.momentum l m (fun hδ => h (by simp [hg, hδ]))
    · exact g.momentum l m hg

/-- `g,δg` are (G1) rows; `w ≥ 0` is the spatial
weight; `hg,hδ` give their weighted summability. The conclusion keeps
summability and the exact triangle bound on the complex perturbation.
It therefore applies to both endpoint jet orders, including repeats. -/
theorem jetPropagatorMark_weighted_sum
    {X : Type*} (g δg : X → ℂ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hg : Summable (fun x => ‖g x‖ * w x))
    (hδ : Summable (fun x => ‖δg x‖ * w x)) (θ : ℂ) :
    Summable (fun x => ‖g x + θ * δg x‖ * w x) ∧
      (∑' x, ‖g x + θ * δg x‖ * w x) ≤
        (∑' x, ‖g x‖ * w x) + ‖θ‖ * ∑' x, ‖δg x‖ * w x := by
  have hm := hg.add (hδ.mul_left ‖θ‖)
  have hp (x : X) : ‖g x + θ * δg x‖ * w x ≤
      ‖g x‖ * w x + ‖θ‖ * (‖δg x‖ * w x) := by
    calc
      _ ≤ (‖g x‖ + ‖θ * δg x‖) * w x :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw x)
      _ = _ := by rw [norm_mul]; ring
  have hs := hm.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (hw x)) hp
  refine ⟨hs, (hs.tsum_le_tsum hp hm).trans_eq ?_⟩
  rw [hg.tsum_add (hδ.mul_left ‖θ‖), tsum_mul_left]

/-- The difference row has relative bound `d * C`;
the disc has radius `1/d`. The perturbed shell row is summable and
bounded by `2*C`, exactly the doubled (G1) constant. -/
theorem jetPropagatorMark_weighted_sum_le_two
    {X : Type*} (g δg : X → ℂ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hg : Summable (fun x => ‖g x‖ * w x))
    (hδ : Summable (fun x => ‖δg x‖ * w x))
    (d C : ℝ) (hd : 0 < d) (hC : 0 ≤ C)
    (hgC : (∑' x, ‖g x‖ * w x) ≤ C)
    (hδC : (∑' x, ‖δg x‖ * w x) ≤ d * C)
    (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
    Summable (fun x => ‖g x + θ * δg x‖ * w x) ∧
      (∑' x, ‖g x + θ * δg x‖ * w x) ≤ 2 * C := by
  obtain ⟨hs, hb⟩ := jetPropagatorMark_weighted_sum g δg w hw hg hδ θ
  refine ⟨hs, hb.trans ?_⟩
  calc
    _ ≤ C + ‖θ‖ * (d * C) :=
      add_le_add hgC (mul_le_mul_of_nonneg_left hδC (norm_nonneg _))
    _ ≤ C + d⁻¹ * (d * C) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hθ (mul_nonneg hd.le hC))
    _ = 2 * C := by field_simp; ring

/-- (G3) is zero outside a fixed shell `S`. A complex
linear perturbation has the same support; no enlargement is paid. This
is applied to the Fourier multipliers, with derivatives unchanged. -/
theorem jetPropagatorMark_support {X : Type*} (S : Set X) (g δg : X → ℂ)
    (hg : ∀ x, x ∉ S → g x = 0) (hδ : ∀ x, x ∉ S → δg x = 0)
    (θ : ℂ) : ∀ x, x ∉ S → g x + θ * δg x = 0 := by
  intro x hx
  rw [hg x hx, hδ x hx, mul_zero, add_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_weighted_sum`

```lean
theorem jetPropagatorMark_weighted_sum
 {X: Type*} (g δg: X → ℂ) (w: X → ℝ) (hw: ∀ x, 0 ≤ w x)
 (hg: Summable (fun x => ‖g x‖ * w x))
 (hδ : Summable (fun x => ‖δg x‖ * w x)) (θ : ℂ):
 Summable (fun x => ‖g x + θ * δg x‖ * w x) ∧
 (∑' x, ‖g x + θ * δg x‖ * w x) ≤
 (∑' x, ‖g x‖ * w x) + ‖θ‖ * ∑' x, ‖δg x‖ * w x
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_weighted_sum_le_two`

```lean
theorem jetPropagatorMark_weighted_sum_le_two
 {X: Type*} (g δg: X → ℂ) (w: X → ℝ) (hw: ∀ x, 0 ≤ w x)
 (hg: Summable (fun x => ‖g x‖ * w x))
 (hδ : Summable (fun x => ‖δg x‖ * w x))
 (d C: ℝ) (hd: 0 < d) (hC: 0 ≤ C)
 (hgC: (∑' x, ‖g x‖ * w x) ≤ C)
 (hδC: (∑' x, ‖δg x‖ * w x) ≤ d * C)
 (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹):
 Summable (fun x => ‖g x + θ * δg x‖ * w x) ∧
 (∑' x, ‖g x + θ * δg x‖ * w x) ≤ 2 * C
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_support`

```lean
theorem jetPropagatorMark_support {X: Type*} (S: Set X) (g δg: X → ℂ)
 (hg: ∀ x, x ∉ S → g x = 0) (hδ : ∀ x, x ∉ S → δg x = 0)
 (θ : ℂ): ∀ x, x ∉ S → g x + θ * δg x = 0
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.
-/
