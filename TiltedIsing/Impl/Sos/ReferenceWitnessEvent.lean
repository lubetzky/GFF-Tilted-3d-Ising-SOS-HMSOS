-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputSixClassNode

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge

/-- The SOS reference event:
a fixed-label six-class witness through the triangle `x`, of at least
`s` lozenges, occurs in the reference matching. No history is selected. -/
def sosReferenceWitnessEvent (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (M : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : Prop :=
  ∃ W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂,
    (∃ e ∈ W, x ∈ e) ∧ s ≤ W.card ∧ (W : Set _) ⊆ M

end TiltedIsing.Impl.Sos
end

/-!
## `sec:sos-physical-limit#def-witness-event`

```lean
def sosReferenceWitnessEvent (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (M : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : Prop :=
  ∃ W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂,
    (∃ e ∈ W, x ∈ e) ∧ s ≤ W.card ∧ (W : Set _) ⊆ M
```

* Witness family and parameters: `sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂`.
* Reference triangle and size: `x,s`; the definition also applies when `s = 0`.
* Through `x`: `∃ e ∈ W, x ∈ e`; size at least `s`: `s ≤ W.card`.
* Occurrence in the reference alone: `(W : Set _) ⊆ M`; no history or activity premise.
* Event: the existential predicate on reference matchings `M`.
-/
