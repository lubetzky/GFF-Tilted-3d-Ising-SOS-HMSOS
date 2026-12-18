-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryUniqueness

/-! # Reference-independent intrinsic planar history carriers

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Whole-fiber copying gives inverse operations on
the full actual histories in a common physical footprint window.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Intrinsic histories whose actual assigned physical footprints lie in
the prescribed common pattern. No chosen modification window is stored. -/
abbrev SosFinitePlanarPatternHistory (φ : PlanarFootprintReference) (P : Set OrientedReferenceFace) :=
  {h : SosFinitePlanarHistory φ // ∀ d, h.assignedFootprint d ⊆ P}

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- The copied actual history has all its assigned footprints in the same
physical pattern, so the reverse copying operation is defined. -/
theorem rebase_footprints_subset :
    ∀ d, (h.rebase ψ P hP hψP).assignedFootprint d ⊆ P := by
  intro d
  obtain ⟨a, rfl⟩ := (h.rebaseDefectEquiv ψ P hP hψP).surjective d
  rw [h.rebase_assignedFootprint]
  exact hP a

/-- Reversing the reference change recovers the entire intrinsic history.
Uniqueness of the unordered actual families reduces the inverse law to
the two physical spin fields, with no loss of dependent inner data. -/
theorem rebase_roundtrip (hφP : P ⊆ orientedReferenceFaces φ.spin) :
    (h.rebase ψ P hP hψP).rebase φ P (h.rebase_footprints_subset ψ P hP hψP) hφP = h := by
  have hH : (h.rebase ψ P hP hψP).rebaseIntermediate φ = h.intermediate.1 := by
    apply planarHistory_rebaseSpin_roundtrip
    intro c hc
    exact h.intermediate_reference_eq ψ P hP hψP c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  have hF : (h.rebase ψ P hP hψP).rebaseFinal φ = h.finalState.1 := by
    change planarHistory_rebaseSpin 1
      (planarHistory_rebaseSpin 1 h.finalState.1 h.intermediate.1 (h.rebaseIntermediate ψ))
      (h.rebaseIntermediate ψ) ((h.rebase ψ P hP hψP).rebaseIntermediate φ) = h.finalState.1
    rw [hH]
    apply planarHistory_rebaseSpin_roundtrip
    intro c hc
    exact h.final_reference_eq ψ P hP hψP c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  exact planarHistory_eq_of_states _ _ hH hF

end SosFinitePlanarHistory

/-- Weight-preserving actual history carrier equivalence for any two
planar references containing a common physical pattern. Periods and
auxiliary realizations are absent from both sides of the equivalence. -/
def planarHistory_patternHistoryEquiv (φ ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace)
    (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin) :
    SosFinitePlanarPatternHistory φ P ≃ SosFinitePlanarPatternHistory ψ P where
  toFun h := ⟨h.1.rebase ψ P h.2 hPψ, h.1.rebase_footprints_subset ψ P h.2 hPψ⟩
  invFun h := ⟨h.1.rebase φ P h.2 hPφ, h.1.rebase_footprints_subset φ P h.2 hPφ⟩
  left_inv h := Subtype.ext (h.1.rebase_roundtrip ψ P h.2 hPψ hPφ)
  right_inv h := Subtype.ext (h.1.rebase_roundtrip φ P h.2 hPφ hPψ)

/-- Both actual physical energies agree under the reference equivalence. -/
theorem planarHistory_patternHistoryEquiv_excess (φ ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace)
    (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin)
    (h : SosFinitePlanarPatternHistory φ P) :
    (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess1 = h.1.excess1 ∧
    (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess2 = h.1.excess2 ∧
    (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess = h.1.excess :=
  h.1.rebase_excess ψ P h.2 hPψ

end
end TiltedIsing.Impl.Sos
end

/-!
## Transport construction

The statements below are verbatim in the module's namespace and section
variables. They are construction and transport helpers; no aggregate
`lem:sos-small-locality` or canonical marked-input node is registered here.

* Reference hypotheses: `φ`, `ψ` are actual ended monotone planar
 references; `τ`, `ρ` in generic ingredients carry exactly the listed
 directional orders and sorting ends. No fixed-period assumption is made.
* Pattern hypotheses: `hP` bounds every actual assigned physical footprint;
 `hPφ`, `hPψ` place the same physical pattern in the two references.
 `hQφ`, `hQψ` place the finite lozenge pattern in both actual tilings.
* Source radius regime: `hR` is the construction regime `2 ≤ historyRadius β`.
 It is used to derive exhaustive footprint containment for every summand.
* Local-agreement clauses: ingredients named `of_localAgreement` expose
 their local input; the pattern and whole-history transports derive that
 input from common normal dots and the carried-footprint formula.
* Quantifiers: every explicit history/member/component binder is universal.
 `∃ N₀, ∀ N ≥ N₀` gives arbitrarily large admissible auxiliary sectors,
 with the threshold before the realized reference and every history.
* Actual data conclusions: the field, support, carrier, graph, slice and
 energy equalities preserve their whole physical carriers, both direction
 labels and every creating owner. The intermediate remains the inner
 stage reference. Exact inverse laws preserve both unordered families.
* Enlargement conclusions: closure containment in a common finite pattern
 is used only in the conditional tube ingredient. For included histories,
 exact enlarged union supplies that containment, so `rebase_summandIncluded`
 has no separate closure-preservation premise. High-excess mass and thin/fat
 labels agree separately.
* Coefficient conclusions: the full/thin/fat sums are the literal sums over
 intrinsic histories. `hlift` is equality of the physical oriented lifts;
 the `of_commonLift` theorem does not itself establish diagonal lift-shift
 covariance. Endpoint-preserving realizations derive `hlift` by face
 projection injectivity. These compare planar sums at periodic references,
 not the actual periodic coefficient tests.
* Translation ingredients: `v` acts on actual cube fields, transverse supports,
 retained orders, sorting constraints and physical bond energy. No window
 or realization is introduced as a counting label.

### `SosFinitePlanarPatternHistory`

```lean
abbrev SosFinitePlanarPatternHistory (φ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
```

### `rebase_footprints_subset`

```lean
theorem rebase_footprints_subset:
 ∀ d, (h.rebase ψ P hP hψP).assignedFootprint d ⊆ P
```

### `rebase_roundtrip`

```lean
theorem rebase_roundtrip (hφP: P ⊆ orientedReferenceFaces φ.spin):
 (h.rebase ψ P hP hψP).rebase φ P (h.rebase_footprints_subset ψ P hP hψP) hφP = h
```

### `planarHistory_patternHistoryEquiv`

```lean
def planarHistory_patternHistoryEquiv (φ ψ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace)
 (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin):
 SosFinitePlanarPatternHistory φ P ≃ SosFinitePlanarPatternHistory ψ P
```

### `planarHistory_patternHistoryEquiv_excess`

```lean
theorem planarHistory_patternHistoryEquiv_excess (φ ψ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace)
 (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin)
 (h: SosFinitePlanarPatternHistory φ P):
 (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess1 = h.1.excess1 ∧
 (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess2 = h.1.excess2 ∧
 (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.excess = h.1.excess
```

-/
