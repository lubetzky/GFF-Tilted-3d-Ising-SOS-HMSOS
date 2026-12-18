-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSecondDerivativeChain
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Exact derivative recurrences for the finite joint history

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The local selector is
affine and the normalization selector is linear. Their Hessians vanish;
the full joint one-step Hessian remains in the inhomogeneous term.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

variable {X E L F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- An affine selector contributes no second derivative to a paired
trajectory. -/
theorem jetSecondDerivative_pair_affine
    (f : X → E) (P : X →L[ℂ] L) (c : L) (x v w : X) (hf : AnalyticAt ℂ f x) :
    fderiv ℂ (fderiv ℂ (fun y => (f y, c + P y))) x v w =
      (fderiv ℂ (fderiv ℂ f) x v w, 0) := by
  let A := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := X) (F := E) (G := L) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := A.hasFDerivAt.comp x
    (hf.fderiv.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const P x))
  have he : (fun y => A (fderiv ℂ f y, P)) =ᶠ[𝓝 x]
      fderiv ℂ (fun y => (f y, c + P y)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    change (fderiv ℂ f y).prod P = _
    exact ((hy.differentiableAt.hasFDerivAt.prodMk (P.hasFDerivAt.const_add c)).fderiv).symm
  have hh := hd.congr_of_eventuallyEq he.symm
  rw [hh.fderiv]
  rfl

/-- The exact first derivative of a step with independent local and
normalization history selectors. -/
theorem jetFderiv_joint_history_step
    (f : X → E) (P : X →L[ℂ] L) (R : X →L[ℂ] ℂ) (c : L)
    (g : (E × L) × ℂ → F) (x v : X)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g ((f x, c + P x), R x)) :
    fderiv ℂ (fun y => g ((f y, c + P y), R y)) x v =
      fderiv ℂ g ((f x, c + P x), R x) ((fderiv ℂ f x v, P v), R v) := by
  have hin := ((hf.differentiableAt.hasFDerivAt.prodMk (P.hasFDerivAt.const_add c)).prodMk R.hasFDerivAt)
  exact congrArg (fun A : X →L[ℂ] F => A v) ((hg.differentiableAt.hasFDerivAt.comp x hin).fderiv)

/-- The exact two-term second-variation recurrence. The joint Hessian
includes normalization derivatives of both carry and contractions. -/
theorem jetSecondDerivative_joint_history_step
    (f : X → E) (P : X →L[ℂ] L) (R : X →L[ℂ] ℂ) (c : L)
    (g : (E × L) × ℂ → F) (x v w : X)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g ((f x, c + P x), R x)) :
    fderiv ℂ (fderiv ℂ (fun y => g ((f y, c + P y), R y))) x v w =
      fderiv ℂ g ((f x, c + P x), R x) ((fderiv ℂ (fderiv ℂ f) x v w, 0), 0) +
        fderiv ℂ (fderiv ℂ g) ((f x, c + P x), R x)
          ((fderiv ℂ f x v, P v), R v) ((fderiv ℂ f x w, P w), R w) := by
  let U := fun y => ((f y, c + P y), R y)
  have hpa : AnalyticAt ℂ (fun y => (f y, c + P y)) x :=
    hf.prod (analyticAt_const.add (P.analyticAt x))
  have hUa := hpa.prod (R.analyticAt x)
  have hUderiv := ((hf.differentiableAt.hasFDerivAt.prodMk (P.hasFDerivAt.const_add c)).prodMk R.hasFDerivAt).fderiv
  change fderiv ℂ (fderiv ℂ (g ∘ U)) x v w = _
  rw [jetSecondDerivative_comp_apply U g x v w hUa hg,
    jetSecondDerivative_pair_linear (fun y => (f y, c + P y)) R x v w hpa,
    jetSecondDerivative_pair_affine f P c x v w hf, hUderiv]
  rfl

/-- A final isometric scale conversion preserves the actual first
derivative vector, without a norm-comparison loss. -/
theorem jetFderiv_isometry_comp_apply
    (e : E ≃ₗᵢ[ℂ] F) (f : X → E) (x v : X) :
    fderiv ℂ (e ∘ f) x v = e (fderiv ℂ f x v) := by
  rw [e.comp_fderiv]
  rfl

/-- The same is true of the actual second derivative vectors. -/
theorem jetSecondDerivative_isometry_comp_apply
    (e : E ≃ₗᵢ[ℂ] F) (f : X → E) (x v w : X) :
    fderiv ℂ (fderiv ℂ (e ∘ f)) x v w = e (fderiv ℂ (fderiv ℂ f) x v w) := by
  rw [e.comp_fderiv', fderiv_continuousLinearEquiv_comp e.toContinuousLinearEquiv]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetSecondDerivative_pair_affine`

```lean
theorem jetSecondDerivative_pair_affine
 (f: X → E) (P: X →L[ℂ] L) (c: L) (x v w: X) (hf: AnalyticAt ℂ f x):
 fderiv ℂ (fderiv ℂ (fun y => (f y, c + P y))) x v w =
 (fderiv ℂ (fderiv ℂ f) x v w, 0)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFderiv_joint_history_step`

```lean
theorem jetFderiv_joint_history_step
 (f: X → E) (P: X →L[ℂ] L) (R: X →L[ℂ] ℂ) (c: L)
 (g: (E × L) × ℂ → F) (x v: X)
 (hf: AnalyticAt ℂ f x) (hg: AnalyticAt ℂ g ((f x, c + P x), R x)):
 fderiv ℂ (fun y => g ((f y, c + P y), R y)) x v =
 fderiv ℂ g ((f x, c + P x), R x) ((fderiv ℂ f x v, P v), R v)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_joint_history_step`

```lean
theorem jetSecondDerivative_joint_history_step
 (f: X → E) (P: X →L[ℂ] L) (R: X →L[ℂ] ℂ) (c: L)
 (g: (E × L) × ℂ → F) (x v w: X)
 (hf: AnalyticAt ℂ f x) (hg: AnalyticAt ℂ g ((f x, c + P x), R x)):
 fderiv ℂ (fderiv ℂ (fun y => g ((f y, c + P y), R y))) x v w =
 fderiv ℂ g ((f x, c + P x), R x) ((fderiv ℂ (fderiv ℂ f) x v w, 0), 0) +
 fderiv ℂ (fderiv ℂ g) ((f x, c + P x), R x)
 ((fderiv ℂ f x v, P v), R v) ((fderiv ℂ f x w, P w), R w)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFderiv_isometry_comp_apply`

```lean
theorem jetFderiv_isometry_comp_apply
 (e: E ≃ₗᵢ[ℂ] F) (f: X → E) (x v: X):
 fderiv ℂ (e ∘ f) x v = e (fderiv ℂ f x v)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_isometry_comp_apply`

```lean
theorem jetSecondDerivative_isometry_comp_apply
 (e: E ≃ₗᵢ[ℂ] F) (f: X → E) (x v w: X):
 fderiv ℂ (fderiv ℂ (e ∘ f)) x v w = e (fderiv ℂ (fderiv ℂ f) x v w)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
