-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# The Cauchy cost of marking a propagator

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`].
This analytic helper isolates the radius-to-mark factor. Its analytic
and boundary hypotheses must be established for the tree series before
it can be applied to the beta increment.
-/

public section
open Metric
namespace TiltedIsing.Impl.RG

/-- `f` is a normed-space-valued analytic family,
continuous on the closed disc of radius `1/d`; `hbound` is the uniform
unmarked bound on its boundary. Cauchy's estimate gives exactly `d*C`.
This helper does not assume or assert analyticity of the flow. -/
theorem jetPropagatorMark_cauchy_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (d C : ℝ) (hd : 0 < d)
    (hf : DiffContOnCl ℂ f (ball 0 d⁻¹))
    (hbound : ∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖f θ‖ ≤ C) :
    ‖deriv f 0‖ ≤ d * C := by
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (inv_pos.mpr hd) hf hbound
  simpa only [div_inv_eq_mul, mul_comm] using h

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_cauchy_of_bound`

```lean
theorem jetPropagatorMark_cauchy_of_bound
 {E: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (f: ℂ → E) (d C: ℝ) (hd: 0 < d)
 (hf: DiffContOnCl ℂ f (ball 0 d⁻¹))
 (hbound: ∀ θ ∈ sphere (0 : ℂ) d⁻¹, ‖f θ‖ ≤ C):
 ‖deriv f 0‖ ≤ d * C
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.
-/
