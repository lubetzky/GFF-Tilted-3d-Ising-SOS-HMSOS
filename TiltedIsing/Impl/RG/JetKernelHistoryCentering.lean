-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointHistoryChain
import Mathlib.Tactic

/-! # Centering the finite-history witnesses

 Translating to an initial kernel preserves
all first and second derivative directions exactly.
-/

public section
namespace TiltedIsing.Impl.RG

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- First derivatives commute exactly with translation of the input. -/
theorem jetFderiv_center (f : X → Y) (c x v : X) :
    fderiv ℂ (fun y => f (c + y)) x v = fderiv ℂ f (c + x) v := by
  rw [fderiv_comp_add_left]

/-- Second derivatives commute exactly with translation of the input. -/
theorem jetSecondDerivative_center (f : X → Y) (c x v w : X) :
    fderiv ℂ (fderiv ℂ (fun y => f (c + y))) x v w =
      fderiv ℂ (fderiv ℂ f) (c + x) v w := by
  have h : fderiv ℂ (fun y => f (c + y)) = fun y => fderiv ℂ f (c + y) := by
    funext y
    exact fderiv_comp_add_left c
  rw [h, fderiv_comp_add_left]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFderiv_center`

```lean
theorem jetFderiv_center (f: X → Y) (c x v: X):
 fderiv ℂ (fun y => f (c + y)) x v = fderiv ℂ f (c + x) v
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetSecondDerivative_center`

```lean
theorem jetSecondDerivative_center (f: X → Y) (c x v w: X):
 fderiv ℂ (fderiv ℂ (fun y => f (c + y))) x v w =
 fderiv ℂ (fderiv ℂ f) (c + x) v w
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
