-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceData

/-! # Creating-owner carriers under planar reference transport

Definition 3.14 [`def:history-footprint`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. All creating owners are
retained, including when more than one outer candidate creates a face.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- Present creating owners by the actual outer-member carrier, without
changing the union or introducing an owner selection. -/
theorem mem_faceCarrier_iff (h : SosFinitePlanarHistory φ) (q r : OrientedReferenceFace) :
    r ∈ h.faceCarrier q ↔
      (r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩ orientedReferenceFaces φ.spin) ∨
      ∃ a : h.OuterDefect, q ∈ orientedReferenceFaces a.1.1.1 \ orientedReferenceFaces φ.spin ∧
        r ∈ h.outerFootprint a := by
  constructor
  · rintro (hr | ⟨d, hd, hq, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨⟨d, hd⟩, hq, hr⟩
  · rintro (hr | ⟨a, hq, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨a.1, a.2, hq, hr⟩

variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- At a common reference endpoint, the outer candidate's actual spin
is unchanged, whether that endpoint is on or off its support. -/
theorem rebaseOuterEquiv_value (a : h.OuterDefect) (c : Cube) (hc : φ.spin c = ψ.spin c) :
    (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 c = a.1.1.1 c := by
  change planarHistory_rebaseSpin 0 a.1.1.1 φ.spin ψ.spin c = _
  exact planarHistory_rebaseSpin_eq_of_reference_eq 0 a.1.1.1 φ.spin ψ.spin c hc

/-- Every creating-owner carrier of an actual inner footprint face agrees
under reference transport. Common faces and new faces are distinguished
by the same actual endpoint spins. -/
theorem rebase_faceCarrier (g : h.InnerDefect) (q : OrientedReferenceFace)
    (hq : q ∈ h.innerFootprint g) :
    (h.rebase ψ P hP hψP).faceCarrier q = h.faceCarrier q := by
  have he₀ := h.inner_originalReference_eq ψ P hP hψP g q.1.1 hq.2.1
  have he₁ := h.inner_originalReference_eq ψ P hP hψP g
    (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2
  have hφψ : q ∈ orientedReferenceFaces ψ.spin ↔ q ∈ orientedReferenceFaces φ.spin :=
    planarHistory_orientedFace_iff_of_endpoint_eq ψ.spin φ.spin q he₀.symm he₁.symm
  have hH₀ := h.rebaseIntermediate_inner_eq ψ P hP hψP g q.1.1 hq.2.1
  have hH₁ := h.rebaseIntermediate_inner_eq ψ P hP hψP g
    (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2
  have hH : q ∈ orientedReferenceFaces (h.rebase ψ P hP hψP).intermediate.1 ↔
      q ∈ orientedReferenceFaces h.intermediate.1 :=
    planarHistory_orientedFace_iff_of_endpoint_eq _ _ q hH₀.symm hH₁.symm
  have hA (a : h.OuterDefect) :
      q ∈ orientedReferenceFaces (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 ↔
        q ∈ orientedReferenceFaces a.1.1.1 :=
    planarHistory_orientedFace_iff_of_endpoint_eq _ _ q
      (h.rebaseOuterEquiv_value ψ P hP hψP a _ he₀)
      (h.rebaseOuterEquiv_value ψ P hP hψP a _ he₁)
  ext r
  rw [mem_faceCarrier_iff, mem_faceCarrier_iff]
  constructor
  · rintro (hr | ⟨a, hnew, hr⟩)
    · exact Or.inl ⟨hr.1, hH.mp hr.2.1, hφψ.mp hr.2.2⟩
    · obtain ⟨a, rfl⟩ := (h.rebaseOuterEquiv ψ P hP hψP).surjective a
      refine Or.inr ⟨a, ⟨(hA a).mp hnew.1, fun hf => hnew.2 (hφψ.mpr hf)⟩, ?_⟩
      rwa [h.rebaseOuterEquiv_footprint ψ P hP hψP a] at hr
  · rintro (hr | ⟨a, hnew, hr⟩)
    · exact Or.inl ⟨hr.1, hH.mpr hr.2.1, hφψ.mpr hr.2.2⟩
    · refine Or.inr ⟨h.rebaseOuterEquiv ψ P hP hψP a,
        ⟨(hA a).mpr hnew.1, fun hf => hnew.2 (hφψ.mp hf)⟩, ?_⟩
      rwa [h.rebaseOuterEquiv_footprint ψ P hP hψP a]

/-- The carried inner footprint retains every creating owner's full
physical outer footprint under the actual reference transport. -/
theorem rebaseInnerEquiv_carriedFootprint (g : h.InnerDefect) :
    (h.rebase ψ P hP hψP).carriedFootprint (h.rebaseInnerEquiv ψ P hP hψP g) =
      h.carriedFootprint g := by
  ext r
  unfold carriedFootprint
  rw [h.rebaseInnerEquiv_footprint ψ P hP hψP g]
  constructor
  · intro hr
    obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion₂.mpr ⟨q, hq, by rwa [h.rebase_faceCarrier ψ P hP hψP g q hq] at hr⟩
  · intro hr
    obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion₂.mpr ⟨q, hq, by rwa [h.rebase_faceCarrier ψ P hP hψP g q hq]⟩

/-- Every assigned physical footprint agrees, with its stage label. -/
theorem rebase_assignedFootprint (d : h.Defect) :
    (h.rebase ψ P hP hψP).assignedFootprint (h.rebaseDefectEquiv ψ P hP hψP d) =
      h.assignedFootprint d := by
  cases d with
  | inl a => exact h.rebaseOuterEquiv_footprint ψ P hP hψP a
  | inr g => exact h.rebaseInnerEquiv_carriedFootprint ψ P hP hψP g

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

### `mem_faceCarrier_iff`

```lean
theorem mem_faceCarrier_iff (h: SosFinitePlanarHistory φ) (q r: OrientedReferenceFace):
 r ∈ h.faceCarrier q ↔
 (r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩ orientedReferenceFaces φ.spin) ∨
 ∃ a: h.OuterDefect, q ∈ orientedReferenceFaces a.1.1.1 \ orientedReferenceFaces φ.spin ∧
 r ∈ h.outerFootprint a
```

### `rebaseOuterEquiv_value`

```lean
theorem rebaseOuterEquiv_value (a: h.OuterDefect) (c: Cube) (hc: φ.spin c = ψ.spin c):
 (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 c = a.1.1.1 c
```

### `rebase_faceCarrier`

```lean
theorem rebase_faceCarrier (g: h.InnerDefect) (q: OrientedReferenceFace)
 (hq: q ∈ h.innerFootprint g):
 (h.rebase ψ P hP hψP).faceCarrier q = h.faceCarrier q
```

### `rebaseInnerEquiv_carriedFootprint`

```lean
theorem rebaseInnerEquiv_carriedFootprint (g: h.InnerDefect):
 (h.rebase ψ P hP hψP).carriedFootprint (h.rebaseInnerEquiv ψ P hP hψP g) =
 h.carriedFootprint g
```

### `rebase_assignedFootprint`

```lean
theorem rebase_assignedFootprint (d: h.Defect):
 (h.rebase ψ P hP hψP).assignedFootprint (h.rebaseDefectEquiv ψ P hP hψP d) =
 h.assignedFootprint d
```

-/
