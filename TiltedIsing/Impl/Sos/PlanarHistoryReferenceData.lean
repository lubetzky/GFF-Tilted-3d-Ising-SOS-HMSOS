-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFamilyEquiv

/-! # Physical data of the full planar reference transport

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual outer and inner
members are copied bijectively, retaining their physical footprints.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Oriented-face membership depends on the two endpoint spins, including
the occupied-side label. -/
theorem planarHistory_orientedFace_iff_of_endpoint_eq (σ τ : Cube → Bool)
    (q : OrientedReferenceFace) (h₀ : σ q.1.1 = τ q.1.1)
    (h₁ : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = τ (q.1.1 + TiltedIsing.unitVec q.1.2)) :
    q ∈ orientedReferenceFaces σ ↔ q ∈ orientedReferenceFaces τ := by
  change (σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ σ q.1.1 = q.2) ↔ _
  rw [h₀, h₁]
  rfl

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- Actual outer members are copied with their full sorting fibers. -/
def rebaseOuterEquiv : h.OuterDefect ≃ (h.rebase ψ P hP hψP).OuterDefect :=
  planarHistory_rebaseFamilyEquiv 0 φ.spin ψ.spin h.outerDefects
    (tetris_eq_self_of_antitone 0 ψ.spin (ψ.ends 0) (planarHistory_reference_orders ψ).1)
    (planarHistory_reference_orders ψ).2.2
    (fun d hd => planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
      (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
      (φ.ends 0) (ψ.ends 0) _ ((hP (.inl ⟨d, hd⟩)).trans hψP))

/-- Actual inner members are copied relative to the rebuilt intermediate. -/
def rebaseInnerEquiv : h.InnerDefect ≃ (h.rebase ψ P hP hψP).InnerDefect := by
  have hH := h.rebaseIntermediate_constraints ψ P hP hψP
  exact planarHistory_rebaseFamilyEquiv 1 h.intermediate.1 (h.rebaseIntermediate ψ) h.innerDefects
    (tetris_eq_self_of_antitone 1 _
      (planarHistory_state_ends ⟨h.rebaseIntermediate ψ, hH.1⟩ 1 (ψ.ends 1)) hH.2.2.1)
    hH.2.2.2 (fun d hd => h.rebaseIntermediate_inner_eq ψ P hP hψP ⟨d, hd⟩)

/-- The stage labels remain attached to every actual candidate. -/
def rebaseDefectEquiv : h.Defect ≃ (h.rebase ψ P hP hψP).Defect :=
  Equiv.sumCongr (h.rebaseOuterEquiv ψ P hP hψP) (h.rebaseInnerEquiv ψ P hP hψP)

/-- Full physical outer footprints agree under reference copying. -/
theorem rebaseOuterEquiv_footprint (a : h.OuterDefect) :
    (h.rebase ψ P hP hψP).outerFootprint (h.rebaseOuterEquiv ψ P hP hψP a) =
      h.outerFootprint a := by
  change axisReferenceFootprint 0 ψ.spin (nbhd2 (axisDefectSupport 0
    (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 ψ.spin)) = _
  have hs := planarHistory_rebaseFamilyEquiv_support 0 φ.spin ψ.spin h.outerDefects
    (tetris_eq_self_of_antitone 0 ψ.spin (ψ.ends 0) (planarHistory_reference_orders ψ).1)
    (planarHistory_reference_orders ψ).2.2
    (fun d hd => planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
      (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
      (φ.ends 0) (ψ.ends 0) _ ((hP (.inl ⟨d, hd⟩)).trans hψP)) a
  change axisDefectSupport 0 (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 ψ.spin =
    axisDefectSupport 0 a.1.1.1 φ.spin at hs
  rw [hs]
  exact (planarHistory_footprint_eq_of_localAgreement 0 φ.spin ψ.spin _
    (planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
      (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
      (φ.ends 0) (ψ.ends 0) _ ((hP (.inl a)).trans hψP))).symm

/-- Full physical inner footprints agree at their actual intermediate
references, prior to carrying them back to the original reference. -/
theorem rebaseInnerEquiv_footprint (g : h.InnerDefect) :
    (h.rebase ψ P hP hψP).innerFootprint (h.rebaseInnerEquiv ψ P hP hψP g) =
      h.innerFootprint g := by
  have hH := h.rebaseIntermediate_constraints ψ P hP hψP
  have hs := planarHistory_rebaseFamilyEquiv_support 1 h.intermediate.1 (h.rebaseIntermediate ψ)
    h.innerDefects (tetris_eq_self_of_antitone 1 _
      (planarHistory_state_ends ⟨h.rebaseIntermediate ψ, hH.1⟩ 1 (ψ.ends 1)) hH.2.2.1)
    hH.2.2.2 (fun d hd => h.rebaseIntermediate_inner_eq ψ P hP hψP ⟨d, hd⟩) g
  change axisReferenceFootprint 1 (h.rebaseIntermediate ψ) (nbhd2 (axisDefectSupport 1
    (h.rebaseInnerEquiv ψ P hP hψP g).1.1.1 (h.rebaseIntermediate ψ))) = _
  change axisDefectSupport 1 (h.rebaseInnerEquiv ψ P hP hψP g).1.1.1 (h.rebaseIntermediate ψ) =
    axisDefectSupport 1 g.1.1.1 h.intermediate.1 at hs
  rw [hs]
  exact (planarHistory_footprint_eq_of_localAgreement 1 h.intermediate.1 (h.rebaseIntermediate ψ) _
    (h.rebaseIntermediate_inner_eq ψ P hP hψP g)).symm

end SosFinitePlanarHistory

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

### `planarHistory_orientedFace_iff_of_endpoint_eq`

```lean
theorem planarHistory_orientedFace_iff_of_endpoint_eq (σ τ : Cube → Bool)
 (q: OrientedReferenceFace) (h₀ : σ q.1.1 = τ q.1.1)
 (h₁ : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = τ (q.1.1 + TiltedIsing.unitVec q.1.2)):
 q ∈ orientedReferenceFaces σ ↔ q ∈ orientedReferenceFaces τ
```

### `rebaseOuterEquiv`

```lean
def rebaseOuterEquiv: h.OuterDefect ≃ (h.rebase ψ P hP hψP).OuterDefect
```

### `rebaseInnerEquiv`

```lean
def rebaseInnerEquiv: h.InnerDefect ≃ (h.rebase ψ P hP hψP).InnerDefect
```

### `rebaseDefectEquiv`

```lean
def rebaseDefectEquiv: h.Defect ≃ (h.rebase ψ P hP hψP).Defect
```

### `rebaseOuterEquiv_footprint`

```lean
theorem rebaseOuterEquiv_footprint (a: h.OuterDefect):
 (h.rebase ψ P hP hψP).outerFootprint (h.rebaseOuterEquiv ψ P hP hψP a) =
 h.outerFootprint a
```

### `rebaseInnerEquiv_footprint`

```lean
theorem rebaseInnerEquiv_footprint (g: h.InnerDefect):
 (h.rebase ψ P hP hψP).innerFootprint (h.rebaseInnerEquiv ψ P hP hψP g) =
 h.innerFootprint g
```

-/
