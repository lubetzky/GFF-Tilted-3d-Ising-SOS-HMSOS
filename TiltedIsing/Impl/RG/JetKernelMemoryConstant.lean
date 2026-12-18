-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistorySecondBound
public import TiltedIsing.Impl.RG.JetKernelHistoryBetaBounds
import Mathlib.Tactic

/-! # A common short-memory constant

 This constant is chosen from the numerical
flow record before histories, terminal scales and charts.
-/

public section
namespace TiltedIsing.Impl.RG

/-- A single numerical constant for all the clauses. -/
@[expose] noncomputable def JetFlowConstants.calculusMemoryConstant (C : JetFlowConstants) : ℝ :=
  1 + |C.calculusBetaConstant| + |3 * C.cS * C.calculusBetaConstant| +
    |C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc| +
      |C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay)|

/-- Every required coefficient is dominated by the common positive constant. -/
theorem jetFlowConstants_calculusMemoryConstant_bounds (C : JetFlowConstants) :
    0 < C.calculusMemoryConstant ∧
    C.calculusBetaConstant ≤ C.calculusMemoryConstant ∧
    3 * C.cS * C.calculusBetaConstant ≤ C.calculusMemoryConstant ∧
    C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc ≤ C.calculusMemoryConstant ∧
    C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay) ≤ C.calculusMemoryConstant := by
  dsimp only [JetFlowConstants.calculusMemoryConstant]
  have h1 := abs_nonneg C.calculusBetaConstant
  have h2 := abs_nonneg (3 * C.cS * C.calculusBetaConstant)
  have h3 := abs_nonneg (C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc)
  have h4 := abs_nonneg (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay))
  have l1 := le_abs_self C.calculusBetaConstant
  have l2 := le_abs_self (3 * C.cS * C.calculusBetaConstant)
  have l3 := le_abs_self (C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc)
  have l4 := le_abs_self (C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay))
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowConstants_calculusMemoryConstant_bounds`

```lean
theorem jetFlowConstants_calculusMemoryConstant_bounds (C: JetFlowConstants):
 0 < C.calculusMemoryConstant ∧
 C.calculusBetaConstant ≤ C.calculusMemoryConstant ∧
 3 * C.cS * C.calculusBetaConstant ≤ C.calculusMemoryConstant ∧
 C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc ≤ C.calculusMemoryConstant ∧
 C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay) ≤ C.calculusMemoryConstant
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
