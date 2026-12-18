-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSecondDerivativePropagation
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! # The actual second Fréchet chain rule in marked directions

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The second derivative is
computed for actual analytic maps, before estimating either summand.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

/-- The two terms of the second chain rule on actual analytic functions.
The outer map may include both normalization carry and contractions. -/
theorem jetSecondDerivative_comp_apply
    (f : X → E) (g : E → F) (x v w : X)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    fderiv ℂ (fderiv ℂ (g ∘ f)) x v w =
      fderiv ℂ g (f x) (fderiv ℂ (fderiv ℂ f) x v w) +
        fderiv ℂ (fderiv ℂ g) (f x) (fderiv ℂ f x v) (fderiv ℂ f x w) := by
  have hc := (hg.fderiv.differentiableAt.hasFDerivAt.comp x
    hf.differentiableAt.hasFDerivAt).clm_comp hf.fderiv.differentiableAt.hasFDerivAt
  have he : (fun y => (fderiv ℂ g (f y)).comp (fderiv ℂ f y)) =ᶠ[𝓝 x]
      fderiv ℂ (g ∘ f) := by
    filter_upwards [hf.eventually_analyticAt,
      hf.continuousAt hg.eventually_analyticAt] with y hy hgy
    exact (fderiv_comp y hgy.differentiableAt hy.differentiableAt).symm
  have hh := hc.congr_of_eventuallyEq he.symm
  rw [hh.fderiv]
  rfl

/-- The marked second derivative obeys the inhomogeneous chain estimate.
Only the propagated second variation pays the outer first-derivative
bound; the Hessian term pays the two first variations separately. -/
theorem jetSecondDerivative_comp_norm_le
    (f : X → E) (g : E → F) (x v w : X)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x))
    (a b : ℝ) (ha : ‖fderiv ℂ g (f x)‖ ≤ a)
    (hb : ‖fderiv ℂ (fderiv ℂ g) (f x)‖ ≤ b) :
    ‖fderiv ℂ (fderiv ℂ (g ∘ f)) x v w‖ ≤
      a * ‖fderiv ℂ (fderiv ℂ f) x v w‖ +
        b * ‖fderiv ℂ f x v‖ * ‖fderiv ℂ f x w‖ := by
  rw [jetSecondDerivative_comp_apply f g x v w hf hg]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · calc
      _ ≤ ‖fderiv ℂ (fderiv ℂ g) (f x) (fderiv ℂ f x v)‖ * ‖fderiv ℂ f x w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℂ (fderiv ℂ g) (f x)‖ * ‖fderiv ℂ f x v‖) *
          ‖fderiv ℂ f x w‖ := mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

/-- Differentiating a trajectory together with a linear history selector
adds no second-variation term from the selector. -/
theorem jetSecondDerivative_pair_linear
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (f : X → E) (P : X →L[ℂ] L) (x v w : X) (hf : AnalyticAt ℂ f x) :
    fderiv ℂ (fderiv ℂ (fun y => (f y, P y))) x v w =
      (fderiv ℂ (fderiv ℂ f) x v w, 0) := by
  let A := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := X) (F := E) (G := L) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := A.hasFDerivAt.comp x
    (hf.fderiv.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const P x))
  have he : (fun y => A (fderiv ℂ f y, P)) =ᶠ[𝓝 x]
      fderiv ℂ (fun y => (f y, P y)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    change (fderiv ℂ f y).prod P = _
    simpa only [P.fderiv] using (hy.differentiableAt.fderiv_prodMk P.differentiableAt).symm
  have hh := hd.congr_of_eventuallyEq he.symm
  rw [hh.fderiv]
  rfl

/-- The actual second chain rule for a scale map with a separately
selected local/normalization block. The linear selector has no Hessian. -/
theorem jetSecondDerivative_history_step
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
    (f : X → E) (P : X →L[ℂ] L) (g : E × L → F) (x v w : X)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x, P x)) :
    fderiv ℂ (fderiv ℂ (fun y => g (f y, P y))) x v w =
      fderiv ℂ g (f x, P x) (fderiv ℂ (fderiv ℂ f) x v w, 0) +
        fderiv ℂ (fderiv ℂ g) (f x, P x)
          (fderiv ℂ f x v, P v) (fderiv ℂ f x w, P w) := by
  have hp := hf.prod (P.analyticAt x)
  change fderiv ℂ (fderiv ℂ (g ∘ (fun y => (f y, P y)))) x v w = _
  rw [jetSecondDerivative_comp_apply (fun y => (f y, P y)) g x v w hp hg,
    jetSecondDerivative_pair_linear f P x v w hf,
    hf.differentiableAt.fderiv_prodMk P.differentiableAt, P.fderiv]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetSecondDerivative_comp_apply`

```lean
theorem jetSecondDerivative_comp_apply
 (f: X → E) (g: E → F) (x v w: X)
 (hf: AnalyticAt ℂ f x) (hg: AnalyticAt ℂ g (f x)):
 fderiv ℂ (fderiv ℂ (g ∘ f)) x v w =
 fderiv ℂ g (f x) (fderiv ℂ (fderiv ℂ f) x v w) +
 fderiv ℂ (fderiv ℂ g) (f x) (fderiv ℂ f x v) (fderiv ℂ f x w)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_comp_norm_le`

```lean
theorem jetSecondDerivative_comp_norm_le
 (f: X → E) (g: E → F) (x v w: X)
 (hf: AnalyticAt ℂ f x) (hg: AnalyticAt ℂ g (f x))
 (a b: ℝ) (ha: ‖fderiv ℂ g (f x)‖ ≤ a)
 (hb: ‖fderiv ℂ (fderiv ℂ g) (f x)‖ ≤ b):
 ‖fderiv ℂ (fderiv ℂ (g ∘ f)) x v w‖ ≤
 a * ‖fderiv ℂ (fderiv ℂ f) x v w‖ +
 b * ‖fderiv ℂ f x v‖ * ‖fderiv ℂ f x w‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_pair_linear`

```lean
theorem jetSecondDerivative_pair_linear
 {L: Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
 (f: X → E) (P: X →L[ℂ] L) (x v w: X) (hf: AnalyticAt ℂ f x):
 fderiv ℂ (fderiv ℂ (fun y => (f y, P y))) x v w =
 (fderiv ℂ (fderiv ℂ f) x v w, 0)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_history_step`

```lean
theorem jetSecondDerivative_history_step
 {L: Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
 (f: X → E) (P: X →L[ℂ] L) (g: E × L → F) (x v w: X)
 (hf: AnalyticAt ℂ f x) (hg: AnalyticAt ℂ g (f x, P x)):
 fderiv ℂ (fderiv ℂ (fun y => g (f y, P y))) x v w =
 fderiv ℂ g (f x, P x) (fderiv ℂ (fderiv ℂ f) x v w, 0) +
 fderiv ℂ (fderiv ℂ g) (f x, P x)
 (fderiv ℂ f x v, P v) (fderiv ℂ f x w, P w)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
