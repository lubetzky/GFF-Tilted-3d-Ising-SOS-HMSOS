-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFamilyTransport

/-! # Whole two-stage finite planar histories under reference change

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both unordered families and
both full patch identities are rebuilt over the new reference. The local
agreement used by the inner stage is derived from the carried pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- Rebuild the actual final configuration using the rebuilt intermediate
as its stage reference. -/
def rebaseFinal (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference) : Cube → Bool :=
  planarHistory_rebaseSpin 1 h.finalState.1 h.intermediate.1 (h.rebaseIntermediate ψ)

/-- The common carried pattern fixes the intermediate reference on the
whole neighborhood of the final state's actual second-stage support. -/
theorem final_reference_eq (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 h.finalState.1 h.intermediate.1) →
      h.intermediate.1 c = h.rebaseIntermediate ψ c := by
  intro c hc
  obtain ⟨v, hv, hdist⟩ := mem_nbhd2_exists hc
  obtain ⟨d, hd, hvs⟩ := (planarHistory_patch_support_iff 1 h.intermediate.1 h.finalState.1
    h.innerDefects h.innerPatch v).mp hv
  exact h.rebaseIntermediate_inner_eq ψ P hP hψP ⟨d, hd⟩ c
    (mem_nbhd2_of_sqStarDist_le hvs hdist)

/-- All source spin constraints for the two rebuilt states, including
finite modification relative to the new planar reference. -/
theorem rebaseFinal_constraints (h : SosFinitePlanarHistory φ)
    (ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    {c | h.rebaseFinal ψ c ≠ ψ.spin c}.Finite ∧
      tetris 1 (h.rebaseFinal ψ) = h.rebaseIntermediate ψ ∧
      AntitoneIn 2 (h.rebaseFinal ψ) := by
  have hH := h.rebaseIntermediate_constraints ψ P hP hψP
  have hfix : tetris 1 (h.rebaseIntermediate ψ) = h.rebaseIntermediate ψ :=
    tetris_eq_self_of_antitone 1 _
      (planarHistory_state_ends ⟨h.rebaseIntermediate ψ, hH.1⟩ 1 (ψ.ends 1)) hH.2.2.1
  have he := h.final_reference_eq ψ P hP hψP
  have hs : ∀ c, axisPlanePoint 1 c ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1 →
      h.intermediate.1 c = h.rebaseIntermediate ψ c := fun c hc => he c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  refine ⟨?_, ?_, ?_⟩
  · have hrel : {c | h.rebaseFinal ψ c ≠ h.rebaseIntermediate ψ c}.Finite := by
      change {c | planarHistory_rebaseSpin 1 h.finalState.1 h.intermediate.1
        (h.rebaseIntermediate ψ) c ≠ h.rebaseIntermediate ψ c}.Finite
      rw [planarHistory_rebaseSpin_changes 1 h.finalState.1 h.intermediate.1 _ hs]
      exact h.final_relative_finite
    apply (hrel.union hH.1).subset
    intro c hc
    by_cases heq : h.rebaseFinal ψ c = h.rebaseIntermediate ψ c
    · exact Or.inr (fun hq => hc (heq.trans hq))
    · exact Or.inl heq
  · exact planarHistory_rebaseSpin_tetris 1 h.finalState.1 h.intermediate.1 _
      h.spinConstraints.2.1 hfix hs
  · exact planarHistory_rebaseSpin_antitone 1 2 h.finalState.1 h.intermediate.1 _
      h.spinConstraints.2.2.2.2 hH.2.2.2 he

/-- Rebase an entire actual finite planar history. Its local compatibility
with the new reference follows from the prescribed carried pattern; no
transport or confinement ingredient is assumed separately. -/
def rebase (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin) : SosFinitePlanarHistory ψ := by
  have hH := h.rebaseIntermediate_constraints ψ P hP hψP
  have hF := h.rebaseFinal_constraints ψ P hP hψP
  have hfixψ := tetris_eq_self_of_antitone 0 ψ.spin (ψ.ends 0)
    (planarHistory_reference_orders ψ).1
  have hfixH := tetris_eq_self_of_antitone 1 (h.rebaseIntermediate ψ)
    (planarHistory_state_ends ⟨h.rebaseIntermediate ψ, hH.1⟩ 1 (ψ.ends 1)) hH.2.2.1
  have hO : ∀ d ∈ h.outerDefects, ∀ c,
      axisPlanePoint 0 c ∈ nbhd2 (axisDefectSupport 0 d.1.1 φ.spin) → φ.spin c = ψ.spin c := by
    intro d hd
    exact planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
      (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
      (φ.ends 0) (ψ.ends 0) _ ((hP (.inl ⟨d, hd⟩)).trans hψP)
  have hI : ∀ d ∈ h.innerDefects, ∀ c,
      axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 d.1.1 h.intermediate.1) →
        h.intermediate.1 c = h.rebaseIntermediate ψ c := by
    intro d hd
    exact h.rebaseIntermediate_inner_eq ψ P hP hψP ⟨d, hd⟩
  exact {
    intermediate := ⟨h.rebaseIntermediate ψ, hH.1⟩
    finalState := ⟨h.rebaseFinal ψ, hF.1⟩
    spinConstraints := ⟨hH.2.1, hF.2.1, hH.2.2.1, hH.2.2.2, hF.2.2⟩
    outerDefects := planarHistory_rebaseFamily_of_localAgreement 0 φ.spin ψ.spin h.outerDefects
      hfixψ (planarHistory_reference_orders ψ).2.2 hO
    outerSeparated := planarHistory_rebaseFamily_separated 0 φ.spin ψ.spin h.outerDefects
      hfixψ (planarHistory_reference_orders ψ).2.2 hO h.outerSeparated
    outerPatch := planarHistory_rebaseFamily_realizes 0 φ.spin ψ.spin h.outerDefects
      hfixψ (planarHistory_reference_orders ψ).2.2 hO h.intermediate.1 h.outerPatch
    innerDefects := planarHistory_rebaseFamily_of_localAgreement 1 h.intermediate.1
      (h.rebaseIntermediate ψ) h.innerDefects hfixH hH.2.2.2 hI
    innerSeparated := planarHistory_rebaseFamily_separated 1 h.intermediate.1
      (h.rebaseIntermediate ψ) h.innerDefects hfixH hH.2.2.2 hI h.innerSeparated
    innerPatch := planarHistory_rebaseFamily_realizes 1 h.intermediate.1
      (h.rebaseIntermediate ψ) h.innerDefects hfixH hH.2.2.2 hI h.finalState.1 h.innerPatch }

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

### `rebaseFinal`

```lean
def rebaseFinal (h: SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference): Cube → Bool
```

### `final_reference_eq`

```lean
theorem final_reference_eq (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin):
 ∀ c, axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 h.finalState.1 h.intermediate.1) →
 h.intermediate.1 c = h.rebaseIntermediate ψ c
```

### `rebaseFinal_constraints`

```lean
theorem rebaseFinal_constraints (h: SosFinitePlanarHistory φ)
 (ψ : PlanarFootprintReference) (P: Set OrientedReferenceFace)
 (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin):
 {c | h.rebaseFinal ψ c ≠ ψ.spin c}.Finite ∧
 tetris 1 (h.rebaseFinal ψ) = h.rebaseIntermediate ψ ∧
 AntitoneIn 2 (h.rebaseFinal ψ)
```

### `rebase`

```lean
def rebase (h: SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace) (hP: ∀ d, h.assignedFootprint d ⊆ P)
 (hψP: P ⊆ orientedReferenceFaces ψ.spin): SosFinitePlanarHistory ψ
```

-/
