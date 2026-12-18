-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.HistoryFiber
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.Tetris.SortingPeriodic

import TiltedIsing.Impl.Models.Basic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open Filter TiltedIsing.Impl.Tetris

/-- The finite-volume monotone references of the periodic source setting. -/
abbrev SosPeriodicMonotoneReference (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {φ : Cube → Bool // φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧ IsMonotoneSurface φ}

/-- Aggregate the finite-volume two-step identity and its truncation limit from
`HistoryFiber.lean` (Proposition 3.17 [`prop:sos-history-fiber`]). -/
theorem sosHistoryFiber_identity (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    (∀ β : ℝ,
      sosHistoryPartitionFunction n Θ₁ Θ₂ M φ.1 β =
        sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β) ∧
    (∀ β : ℝ,
      Tendsto (fun J => sosHistoryIteratedTruncatedPartitionFunction
        n Θ₁ Θ₂ M J φ.1 β) atTop
          (nhds (sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β))) := by
  let h := sosHistoryFiber_truncationLimit n Θ₁ Θ₂ M φ.1 φ.2.1 φ.2.2
  refine ⟨?_, ?_⟩
  · exact h.2.2.2
  · intro β
    have hlimit := h.2.2.1 β
    have hfinite (J : ℕ) :
        sosHistoryIteratedTruncatedPartitionFunction n Θ₁ Θ₂ M J φ.1 β =
          sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ.1 β :=
      (sosHistoryFiber_partitionByIntermediate n Θ₁ Θ₂ M J φ.1 β
        φ.2.1 φ.2.2).symm
    have hlimit' := Tendsto.congr'
      (Filter.Eventually.of_forall fun J => (hfinite J).symm) hlimit
    rw [h.2.2.2 β] at hlimit'
    exact hlimit'

/-!
## `prop:sos-history-fiber`

```lean
theorem sosHistoryFiber_identity (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    (∀ β : ℝ,
      sosHistoryPartitionFunction n Θ₁ Θ₂ M φ.1 β =
        sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β) ∧
    (∀ β : ℝ,
      Tendsto (fun J => sosHistoryIteratedTruncatedPartitionFunction
        n Θ₁ Θ₂ M J φ.1 β) atTop
          (nhds (sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β)))
```

* Finite periodic monotone reference: `φ`.
* Inverse-step fiber sum over intermediate HMSOS surfaces: first equality, for every `β`.
* Limit of the truncated iterated sum as `J → ∞`: second conjunct, for every `β`.
* Source's probability-law finiteness caveat (eq. (3.17) [`eq:sos-history-fiber`]): retained as a usage restriction in the
  source; this Lean declaration states partition-function identities and does not define a
  probability law.

```text
'TiltedIsing.Impl.Sos.sosHistoryFiber_identity' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end
