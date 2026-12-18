-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniformly dominated continuity for moving first-step series

This helper isolates the truncation-and-envelope argument in
the proof of Lemma 5.27 [`lem:moving-first-integration`]: pointwise continuity of each fixed
term and a summable envelope uniform in the moving parameter imply
continuity of the full coefficient or moment series. It is not the source
step `lem:moving-first-integration#endpoint-jets-continuity`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Uniform summable domination passes continuity of each fixed-position
coefficient to its full absolutely convergent series. The same lemma applies
to the moment-weighted series defining the Fourier jets when its own common
majorant is summable. -/
theorem movingFirstIntegration_uniformSeriesContinuous
    {Y I : Type*} [TopologicalSpace Y]
    (a : Y → I → ℂ) (majorant : I → ℝ)
    (ha : ∀ i, Continuous fun y => a y i)
    (hmajorant : Summable majorant)
    (hbound : ∀ y i, ‖a y i‖ ≤ majorant i) :
    Continuous fun y => ∑' i, a y i := by
  exact continuous_tsum ha hmajorant (fun i y => hbound y i)

end TiltedIsing.Impl.RG

/-!
## Helper statement — uniform series continuity

Lean statement, verbatim:

```lean
theorem movingFirstIntegration_uniformSeriesContinuous
    {Y I : Type*} [TopologicalSpace Y]
    (a : Y → I → ℂ) (majorant : I → ℝ)
    (ha : ∀ i, Continuous fun y => a y i)
    (hmajorant : Summable majorant)
    (hbound : ∀ y i, ‖a y i‖ ≤ majorant i) :
    Continuous fun y => ∑' i, a y i
```

- Moving parameter: `y : Y`.
- Fixed-position coefficient family: `a y i`; `ha` records continuity at each fixed
  position/index `i`.
- Uniform truncation control: `majorant` is summable and bounds every term for every `y`.
- Conclusion: the absolutely convergent full series is continuous in `y`; applying the same
  theorem with moment-weighted summands gives continuity of the Fourier jets.
- Source argument isolated: the proof of Lemma 5.27 [`lem:moving-first-integration`].
- This is a helper only and is not a proof of the graph node's endpoint or jet estimates.
-/

