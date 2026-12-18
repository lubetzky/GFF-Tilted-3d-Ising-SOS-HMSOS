-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InteractingWitnessCount

import Mathlib.Tactic

/-!
# The marked-union coefficient

This is the finite coefficient sum at eq. (5.58) [`eq:marked-union-coefficient`]. It reuses the
admissible coefficient family, torus pattern carrier, and marked-witness carrier already defined
in `DefsAdmissible` and `InteractingWitnessCount`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open Classical

/-- The coefficient `b_{x,s}(U)` formed by merging a marked witness with the disjoint
coefficient patterns that overlap it (eq. (5.58) [`eq:marked-union-coefficient`]). -/
noncomputable def markedUnionCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (_hU : IsConnectedRGPartialMatching U) : ℝ := by
  classical
  exact ∑ W ∈ (marked.marked β ξ T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U),
    ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U),
      ∏ P ∈ C, D.torusCoefficient β ξ T hT P

/-! ### Statement — `eq:marked-union-coefficient`

Lean statement, verbatim:

```lean
noncomputable def markedUnionCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (_hU : IsConnectedRGPartialMatching U) : ℝ := by
  classical
  exact ∑ W ∈ (marked.marked β ξ T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U),
    ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U),
      ∏ P ∈ C, D.torusCoefficient β ξ T hT P
```

- Coefficients `c(P)=c_{β,Γ}(P)` from `def:rg-admissible`: `D.torusCoefficient β ξ T hT P`.
- Witness family `scW_N`: `marked.marked β ξ T hT`.
- Fixed triangle `x`, threshold `s ≥ 1`, and connected partial matching of labelled edge orbits
  `U`: arguments `x`,
  `s`, `_hs`, `U`, and `_hU`.
- Outer witnesses contain `x`, have size at least `s`, and satisfy `W ⊆ U`: the outer
  `filter` predicate.
- Inner families have pairwise disjoint supports, are contained in `U`, meet the witness
  support, and satisfy `W ∪ ⋃ P_i = U`: `IsRGMarkedOverlapFamily`.
- Product of coefficients, with the empty family permitted: the finite product over `C`;
  `Finset.univ` includes `∅`.
-/

end TiltedIsing.Impl.RG

