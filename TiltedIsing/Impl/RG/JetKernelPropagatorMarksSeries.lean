-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCauchy
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Propagator marks in a normally convergent tree series

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`].
This analytic assembly helper applies to any selected family, including
trees with an initial leaf. Its normal majorant must be supplied by the
tree estimate; it is not asserted for the actual flow in this module.
-/

public section
open Metric
namespace TiltedIsing.Impl.RG

/-- Normal convergence on the closed perturbation disc gives the
analyticity and boundary continuity needed for Cauchy's estimate.
The majorant is independent of the complex perturbation parameter. -/
theorem jetPropagatorMark_series_diffContOnCl
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 d⁻¹))
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖F i θ‖ ≤ u i) :
    DiffContOnCl ℂ (fun θ => ∑' i, F i θ) (ball 0 d⁻¹) := by
  constructor
  · exact Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => (hF i).differentiableOn) isOpen_ball
      (fun i θ hθ => hbound i θ (ball_subset_closedBall hθ))
  · rw [closure_ball (0 : ℂ) (ne_of_gt (inv_pos.mpr hd))]
    apply continuousOn_tsum
      (fun i => by simpa only [closure_ball (0 : ℂ) (ne_of_gt (inv_pos.mpr hd))]
        using (hF i).continuousOn) hu hbound

/-- Differentiating the entire normally convergent family is exactly
the sum of its marked terms. Cauchy bounds the absolute marked sum by
`d` times the unmarked normal majorant, with no cofactor expansion.
This is an internal analytic helper, not the propagation
estimate and not an assumption that a physical tree series converges. -/
theorem jetPropagatorMark_series_derivative_of_normal_bound
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 d⁻¹))
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖F i θ‖ ≤ u i) :
    HasSum (fun i => deriv (F i) 0) (deriv (fun θ => ∑' i, F i θ) 0) ∧
      Summable (fun i => ‖deriv (F i) 0‖) ∧
      (∑' i, ‖deriv (F i) 0‖) ≤ d * ∑' i, u i := by
  have hb (i : I) : ‖deriv (F i) 0‖ ≤ d * u i :=
    jetPropagatorMark_cauchy_of_bound (F i) d (u i) hd (hF i)
      (fun θ hθ => hbound i θ (sphere_subset_closedBall hθ))
  have hs : Summable (fun i => d * u i) := hu.mul_left d
  have hnorm : Summable (fun i => ‖deriv (F i) 0‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hs
  refine ⟨?_, hnorm, ?_⟩
  · exact Complex.hasSum_deriv_of_summable_norm hu
      (fun i => (hF i).differentiableOn) isOpen_ball
      (fun i θ hθ => hbound i θ (ball_subset_closedBall hθ))
      (by simpa only [mem_ball, dist_self] using inv_pos.mpr hd)
  · calc
      _ ≤ ∑' i, d * u i := hnorm.tsum_le_tsum hb hs
      _ = _ := tsum_mul_left

/-- For polynomial tree coefficients, normal convergence alone supplies
all analytic hypotheses of the preceding theorem. The resulting marked
series is absolutely summable and is the derivative of the full series. -/
theorem jetPropagatorMark_polynomial_series_derivative
    {I : Type*} (P : I → Polynomial ℂ) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖(P i).eval θ‖ ≤ u i) :
    HasSum (fun i => deriv (fun θ => (P i).eval θ) 0)
      (deriv (fun θ => ∑' i, (P i).eval θ) 0) ∧
      Summable (fun i => ‖deriv (fun θ => (P i).eval θ) 0‖) ∧
      (∑' i, ‖deriv (fun θ => (P i).eval θ) 0‖) ≤ d * ∑' i, u i := by
  apply jetPropagatorMark_series_derivative_of_normal_bound
    (fun i θ => (P i).eval θ) u d hd hu
  · intro i
    exact (P i).differentiable.diffContOnCl
  · exact hbound

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetPropagatorMark_series_diffContOnCl`

```lean
theorem jetPropagatorMark_series_diffContOnCl
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 d⁻¹))
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖F i θ‖ ≤ u i) :
    DiffContOnCl ℂ (fun θ => ∑' i, F i θ) (ball 0 d⁻¹)
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

### `jetPropagatorMark_series_derivative_of_normal_bound`

```lean
theorem jetPropagatorMark_series_derivative_of_normal_bound
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 d⁻¹))
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖F i θ‖ ≤ u i) :
    HasSum (fun i => deriv (F i) 0) (deriv (fun θ => ∑' i, F i θ) 0) ∧
      Summable (fun i => ‖deriv (F i) 0‖) ∧
      (∑' i, ‖deriv (F i) 0‖) ≤ d * ∑' i, u i
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

### `jetPropagatorMark_polynomial_series_derivative`

```lean
theorem jetPropagatorMark_polynomial_series_derivative
    {I : Type*} (P : I → Polynomial ℂ) (u : I → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : Summable u)
    (hbound : ∀ i θ, θ ∈ closedBall (0 : ℂ) d⁻¹ → ‖(P i).eval θ‖ ≤ u i) :
    HasSum (fun i => deriv (fun θ => (P i).eval θ) 0)
      (deriv (fun θ => ∑' i, (P i).eval θ) 0) ∧
      Summable (fun i => ‖deriv (fun θ => (P i).eval θ) 0‖) ∧
      (∑' i, ‖deriv (fun θ => (P i).eval θ) 0‖) ≤ d * ∑' i, u i
```

Quantifiers and hypotheses: exactly the displayed binders, in order.
Conclusion: the proposition following the final binder colon.

This is an internal assembly declaration; no source node is claimed.

-/
