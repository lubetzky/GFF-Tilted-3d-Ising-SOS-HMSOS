-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # A uniform Hessian bound on the smaller analytic ball

Theorem 5.17 [`thm:conditional-renormalized-trees`]. A normally convergent
one-step series with a common norm bound has a common Hessian bound
on a strictly smaller ball. The spaces may be infinite dimensional.
-/

public section
open Metric Set
namespace TiltedIsing.Impl.RG

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Cauchy's first-derivative estimate in a ball, derived from the
Banach-valued Schwarz lemma without compactness of the domain. -/
theorem jetAnalytic_fderiv_norm_le_of_ball_bound
    (f : E → F) (x : E) (r M : ℝ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball hf _ hr
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb y hy, hb x (mem_ball_self hr)])

/-- A common bound on a radius-r ball gives an explicit common second
Fréchet derivative bound at its center. -/
theorem jetAnalytic_hessian_norm_le_of_ball_bound
    (f : E → F) (x : E) (r M : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ (fderiv ℂ f) x‖ ≤ 16 * M / r ^ 2 := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hinc (y : E) (hy : y ∈ ball x (r / 2)) : ball y (r / 2) ⊆ ball x r := by
    intro z hz
    rw [mem_ball] at hy hz ⊢
    exact (dist_triangle z y x).trans_lt (by linarith)
  have hd : ∀ y ∈ ball x (r / 2), ‖fderiv ℂ f y‖ ≤ 4 * M / r := by
    intro y hy
    have hh := jetAnalytic_fderiv_norm_le_of_ball_bound f y (r / 2) M hhalf
      (hf.differentiableOn.mono (hinc y hy)) (fun z hz => hb z (hinc y hy hz))
    convert hh using 1 <;> ring
  have ha : DifferentiableOn ℂ (fderiv ℂ f) (ball x (r / 2)) := by
    intro y hy
    exact (hf y (ball_subset_ball (by linarith) hy)).fderiv.differentiableAt.differentiableWithinAt
  have hh := jetAnalytic_fderiv_norm_le_of_ball_bound (fderiv ℂ f) x
    (r / 2) (4 * M / r) hhalf ha hd
  convert hh using 1 <;> ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetAnalytic_fderiv_norm_le_of_ball_bound`

```lean
theorem jetAnalytic_fderiv_norm_le_of_ball_bound
 (f: E → F) (x: E) (r M: ℝ) (hr: 0 < r)
 (hf: DifferentiableOn ℂ f (ball x r))
 (hb: ∀ y ∈ ball x r, ‖f y‖ ≤ M):
 ‖fderiv ℂ f x‖ ≤ 2 * M / r
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetAnalytic_hessian_norm_le_of_ball_bound`

```lean
theorem jetAnalytic_hessian_norm_le_of_ball_bound
 (f: E → F) (x: E) (r M: ℝ) (hr: 0 < r)
 (hf: AnalyticOnNhd ℂ f (ball x r))
 (hb: ∀ y ∈ ball x r, ‖f y‖ ≤ M):
 ‖fderiv ℂ (fderiv ℂ f) x‖ ≤ 16 * M / r ^ 2
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
