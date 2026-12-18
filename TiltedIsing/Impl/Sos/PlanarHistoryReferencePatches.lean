-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPatternDefectEquiv

/-! # The two actual stage-reference neighborhoods

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]. The prescribed carried pattern determines both
the original-reference neighborhoods of inner supports and the rebuilt
intermediate on those neighborhoods.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- A changed intermediate sorting fiber belongs to an actual outer member. -/
theorem intermediate_support_member (h : SosFinitePlanarHistory φ) (v : Square)
    (hv : v ∈ axisDefectSupport 0 h.intermediate.1 φ.spin) :
    ∃ d ∈ h.outerDefects, v ∈ axisDefectSupport 0 d.1.1 φ.spin := by
  rw [axisDefectSupport_eq_changedCube_image] at hv
  obtain ⟨c, hc, rfl⟩ := hv
  by_contra hn
  push_neg at hn
  exact hc (h.outerPatch.2 c hn)

/-- Any removed original-reference face lies in the footprint of an actual
outer member. Both endpoints are included in its source neighborhood. -/
theorem removedFace_in_outerFootprint (h : SosFinitePlanarHistory φ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.spin \ orientedReferenceFaces h.intermediate.1) :
    ∃ a : h.OuterDefect, q ∈ h.outerFootprint a := by
  have he : ∃ d ∈ h.outerDefects,
      axisPlanePoint 0 q.1.1 ∈ axisDefectSupport 0 d.1.1 φ.spin ∨
      axisPlanePoint 0 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ axisDefectSupport 0 d.1.1 φ.spin := by
    by_contra hn
    push_neg at hn
    have h₀ := h.outerPatch.2 q.1.1 (fun d hd => (hn d hd).1)
    have h₁ := h.outerPatch.2 (q.1.1 + TiltedIsing.unitVec q.1.2) (fun d hd => (hn d hd).2)
    apply hq.2
    change h.intermediate.1 q.1.1 ≠ h.intermediate.1 (q.1.1 + TiltedIsing.unitVec q.1.2) ∧
      h.intermediate.1 q.1.1 = q.2
    rw [h₀, h₁]
    exact hq.1
  obtain ⟨d, hd, he⟩ := he
  have hnb := planarHistory_bond_neighborhood 0 (axisDefectSupport 0 d.1.1 φ.spin) q.1 he
  exact ⟨⟨d, hd⟩, hq.1, hnb.1, hnb.2⟩

/-- The full original-reference neighborhood of each inner support is in
the prescribed carried pattern: a common face carries itself; a removed
face belongs to an outer footprint. -/
theorem inner_referenceFootprint_subset (h : SosFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (g : h.InnerDefect) :
    axisReferenceFootprint 1 φ.spin
      (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1)) ⊆ P := by
  intro q hq
  by_cases hH : q ∈ orientedReferenceFaces h.intermediate.1
  · apply hP (.inr g)
    refine Set.mem_iUnion₂.mpr ⟨q, ⟨hH, hq.2⟩, ?_⟩
    exact Or.inl ⟨rfl, hH, hq.1⟩
  · obtain ⟨a, ha⟩ := h.removedFace_in_outerFootprint q ⟨hq.1, hH⟩
    exact hP (.inl a) ha

/-- A common carried pattern fixes the original reference on every inner
support neighborhood, regardless of the distant exterior tiling. -/
theorem inner_originalReference_eq (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) (g : h.InnerDefect) :
    ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) →
      φ.spin c = ψ.spin c :=
  planarHistory_referenceEq_of_commonFootprint 1 φ.spin ψ.spin
    (planarHistory_reference_orders φ).2.1 (planarHistory_reference_orders ψ).2.1
    (φ.ends 1) (ψ.ends 1) _ ((h.inner_referenceFootprint_subset P hP g).trans hψP)

/-- The same common pattern fixes the reference on the complete
neighborhood of the patched outer support, not only isolated members. -/
theorem intermediate_reference_eq (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    ∀ c, axisPlanePoint 0 c ∈ nbhd2 (axisDefectSupport 0 h.intermediate.1 φ.spin) →
      φ.spin c = ψ.spin c := by
  intro c hc
  obtain ⟨v, hv, hdist⟩ := mem_nbhd2_exists hc
  obtain ⟨d, hd, hvs⟩ := h.intermediate_support_member v hv
  have hn : axisPlanePoint 0 c ∈ nbhd2 (axisDefectSupport 0 d.1.1 φ.spin) :=
    mem_nbhd2_of_sqStarDist_le hvs hdist
  exact planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
    (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
    (φ.ends 0) (ψ.ends 0) _ ((hP (.inl ⟨d, hd⟩)).trans hψP) c hn

/-- Rebuild the actual intermediate over another reference containing the
same carried pattern. The spin constraints are derived below. -/
def rebaseIntermediate (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) : Cube → Bool :=
  planarHistory_rebaseSpin 0 h.intermediate.1 φ.spin ψ.spin

/-- The rebuilt intermediate differs finitely from its new reference and
retains its sorting and both retained coordinate orders. -/
theorem rebaseIntermediate_constraints (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    {c | h.rebaseIntermediate ψ c ≠ ψ.spin c}.Finite ∧
    tetris 0 (h.rebaseIntermediate ψ) = ψ.spin ∧
    AntitoneIn 1 (h.rebaseIntermediate ψ) ∧ AntitoneIn 2 (h.rebaseIntermediate ψ) := by
  have he := h.intermediate_reference_eq ψ P hP hψP
  have hs : ∀ c, axisPlanePoint 0 c ∈ axisDefectSupport 0 h.intermediate.1 φ.spin →
      φ.spin c = ψ.spin c := fun c hc => he c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change {c | planarHistory_rebaseSpin 0 h.intermediate.1 φ.spin ψ.spin c ≠ ψ.spin c}.Finite
    rw [planarHistory_rebaseSpin_changes 0 h.intermediate.1 φ.spin ψ.spin hs]
    exact h.intermediate.2
  · exact planarHistory_rebaseSpin_tetris 0 h.intermediate.1 φ.spin ψ.spin h.spinConstraints.1
      (tetris_eq_self_of_antitone 0 ψ.spin (ψ.ends 0) (planarHistory_reference_orders ψ).1) hs
  · exact planarHistory_rebaseSpin_antitone 0 1 h.intermediate.1 φ.spin ψ.spin
      h.spinConstraints.2.2.1 (planarHistory_reference_orders ψ).2.1 he
  · exact planarHistory_rebaseSpin_antitone 0 2 h.intermediate.1 φ.spin ψ.spin
      h.spinConstraints.2.2.2.1 (planarHistory_reference_orders ψ).2.2 he

/-- The actual intermediate reference agrees on every inner neighborhood.
This is the second-stage input, derived from the carried pattern itself. -/
theorem rebaseIntermediate_inner_eq (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) (g : h.InnerDefect) :
    ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) →
      h.intermediate.1 c = h.rebaseIntermediate ψ c := by
  intro c hc
  have he := h.inner_originalReference_eq ψ P hP hψP g c hc
  by_cases hs : axisPlanePoint 0 c ∈ axisDefectSupport 0 h.intermediate.1 φ.spin
  · exact (if_pos hs).symm
  · exact (planarHistory_eq_off_support 0 h.intermediate.1 φ.spin c hs).trans
      (he.trans (if_neg hs).symm)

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

### `intermediate_support_member`

```lean
theorem intermediate_support_member (h: SosFinitePlanarHistory φ) (v: Square)
 (hv: v ∈ axisDefectSupport 0 h.intermediate.1 φ.spin):
 ∃ d ∈ h.outerDefects, v ∈ axisDefectSupport 0 d.1.1 φ.spin
```

### `removedFace_in_outerFootprint`

```lean
theorem removedFace_in_outerFootprint (h: SosFinitePlanarHistory φ)
 (q: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces φ.spin \ orientedReferenceFaces h.intermediate.1):
 ∃ a: h.OuterDefect, q ∈ h.outerFootprint a
```

### `inner_referenceFootprint_subset`

```lean
theorem inner_referenceFootprint_subset (h: SosFinitePlanarHistory φ)
 (P: Set OrientedReferenceFace) (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (g: h.InnerDefect):
 axisReferenceFootprint 1 φ.spin
 (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1)) ⊆ P
```

### `inner_originalReference_eq`

```lean
theorem inner_originalReference_eq (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin) (g: h.InnerDefect):
 ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) →
 φ.spin c = ψ.spin c
```

### `intermediate_reference_eq`

```lean
theorem intermediate_reference_eq (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin):
 ∀ c, axisPlanePoint 0 c ∈ nbhd2 (axisDefectSupport 0 h.intermediate.1 φ.spin) →
 φ.spin c = ψ.spin c
```

### `rebaseIntermediate`

```lean
def rebaseIntermediate (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference): Cube → Bool
```

### `rebaseIntermediate_constraints`

```lean
theorem rebaseIntermediate_constraints (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin):
 {c | h.rebaseIntermediate ψ c ≠ ψ.spin c}.Finite ∧
 tetris 0 (h.rebaseIntermediate ψ) = ψ.spin ∧
 AntitoneIn 1 (h.rebaseIntermediate ψ) ∧ AntitoneIn 2 (h.rebaseIntermediate ψ)
```

### `rebaseIntermediate_inner_eq`

```lean
theorem rebaseIntermediate_inner_eq (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin) (g: h.InnerDefect):
 ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) →
 h.intermediate.1 c = h.rebaseIntermediate ψ c
```

-/
