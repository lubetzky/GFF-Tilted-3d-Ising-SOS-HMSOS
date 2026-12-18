-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceCarriers
public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest

/-! # Graphs, slices and energies under planar reference transport

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual component decomposition and
complete normal-and-slot incidence slices are preserved.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- Reference transport identifies the entire base overlap graph. -/
def rebaseGraphIso : h.overlapGraph ≃g (h.rebase ψ P hP hψP).overlapGraph where
  toEquiv := h.rebaseDefectEquiv ψ P hP hψP
  map_rel_iff' := by
    intro a b
    change (h.rebaseDefectEquiv ψ P hP hψP a ≠ h.rebaseDefectEquiv ψ P hP hψP b ∧
      ((h.rebase ψ P hP hψP).assignedFootprint (h.rebaseDefectEquiv ψ P hP hψP a) ∩
       (h.rebase ψ P hP hψP).assignedFootprint (h.rebaseDefectEquiv ψ P hP hψP b)).Nonempty) ↔
      (a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty)
    rw [(h.rebaseDefectEquiv ψ P hP hψP).injective.ne_iff,
      h.rebase_assignedFootprint, h.rebase_assignedFootprint]

/-- Every component retains its entire physical footprint. -/
theorem rebase_componentFootprint (C : h.overlapGraph.ConnectedComponent) :
    (h.rebase ψ P hP hψP).componentFootprint
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentFootprint C := by
  let g := h.rebaseGraphIso ψ P hP hψP
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a := g.symm d
    have ha : a ∈ C.supp :=
      SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    have he : h.rebaseDefectEquiv ψ P hP hψP a = d := g.apply_symm_apply d
    rw [← he, h.rebase_assignedFootprint] at hqd
    exact hqd
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨g d,
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd, ?_⟩
    change q ∈ (h.rebase ψ P hP hψP).assignedFootprint (h.rebaseDefectEquiv ψ P hP hψP d)
    rwa [h.rebase_assignedFootprint]

/-- Component lozenge sets retain their full planar positions. -/
theorem rebase_componentTiles (C : h.overlapGraph.ConnectedComponent) :
    (h.rebase ψ P hP hψP).componentTiles
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentTiles C := by
  unfold componentTiles
  simp only [h.rebase_componentFootprint]

/-- Each isolated excess is measured at its actual stage reference and
is preserved by copying all direction-labelled bond weights. -/
theorem rebase_defectExcess (d : h.Defect) :
    (h.rebase ψ P hP hψP).defectExcess (h.rebaseDefectEquiv ψ P hP hψP d) = h.defectExcess d := by
  cases d with
  | inl a =>
    change ((∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseSpin 0 a.1.1.1 φ.spin ψ.spin) ψ.spin b : ℤ) : ℝ) = _
    apply congrArg (fun z : ℤ => (z : ℝ))
    apply tsum_congr
    exact planarHistory_rebaseSpin_bondWeight 0 a.1.1.1 φ.spin ψ.spin
      (planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
        (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
        (φ.ends 0) (ψ.ends 0) _ ((hP (.inl a)).trans hψP))
  | inr g =>
    change ((∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseSpin 1 g.1.1.1 h.intermediate.1 (h.rebaseIntermediate ψ))
        (h.rebaseIntermediate ψ) b : ℤ) : ℝ) = _
    apply congrArg (fun z : ℤ => (z : ℝ))
    apply tsum_congr
    exact planarHistory_rebaseSpin_bondWeight 1 g.1.1.1 h.intermediate.1 _
      (h.rebaseIntermediate_inner_eq ψ P hP hψP g)

/-- Isolated-excess allocations agree for every whole base component. -/
theorem rebase_componentExcess (C : h.overlapGraph.ConnectedComponent) :
    (h.rebase ψ P hP hψP).componentExcess
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentExcess C := by
  let g := h.rebaseGraphIso ψ P hP hψP
  unfold componentExcess
  rw [← g.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  change (if g d ∈ (g.connectedComponentEquiv C).supp then
    (h.rebase ψ P hP hψP).defectExcess (g d) else 0) = _
  have hm : g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  simp only [hm]
  change (if d ∈ C.supp then (h.rebase ψ P hP hψP).defectExcess
    (h.rebaseDefectEquiv ψ P hP hψP d) else 0) = _
  rw [h.rebase_defectExcess]

/-- Both full physical stage energies are retained separately. -/
theorem rebase_excess :
    (h.rebase ψ P hP hψP).excess1 = h.excess1 ∧
    (h.rebase ψ P hP hψP).excess2 = h.excess2 ∧
    (h.rebase ψ P hP hψP).excess = h.excess := by
  have he₁ : (h.rebase ψ P hP hψP).excess1 = h.excess1 := by
    apply congrArg (fun z : ℤ => (z : ℝ))
    apply tsum_congr
    exact planarHistory_rebaseSpin_bondWeight 0 h.intermediate.1 φ.spin ψ.spin
      (h.intermediate_reference_eq ψ P hP hψP)
  have he₂ : (h.rebase ψ P hP hψP).excess2 = h.excess2 := by
    apply congrArg (fun z : ℤ => (z : ℝ))
    apply tsum_congr
    exact planarHistory_rebaseSpin_bondWeight 1 h.finalState.1 h.intermediate.1 _
      (h.final_reference_eq ψ P hP hψP)
  exact ⟨he₁, he₂, by unfold excess; rw [he₁, he₂]⟩

/-- The source stack-cover subsets agree, before cutting into rows. -/
theorem rebase_coverFaces (d : h.Defect) :
    (h.rebase ψ P hP hψP).coverFaces (h.rebaseDefectEquiv ψ P hP hψP d) = h.coverFaces d := by
  cases d with
  | inl a => exact h.rebaseOuterEquiv_footprint ψ P hP hψP a
  | inr g =>
    change (h.rebase ψ P hP hψP).innerFootprint (h.rebaseInnerEquiv ψ P hP hψP g) ∩
      orientedReferenceFaces ψ.spin = h.innerFootprint g ∩ orientedReferenceFaces φ.spin
    rw [h.rebaseInnerEquiv_footprint]
    ext q
    constructor
    · rintro ⟨hq, hf⟩
      refine ⟨hq, ?_⟩
      exact (planarHistory_orientedFace_iff_of_endpoint_eq φ.spin ψ.spin q
        (h.inner_originalReference_eq ψ P hP hψP g _ hq.2.1)
        (h.inner_originalReference_eq ψ P hP hψP g _ hq.2.2)).mpr hf
    · rintro ⟨hq, hf⟩
      refine ⟨hq, ?_⟩
      exact (planarHistory_orientedFace_iff_of_endpoint_eq φ.spin ψ.spin q
        (h.inner_originalReference_eq ψ P hP hψP g _ hq.2.1)
        (h.inner_originalReference_eq ψ P hP hψP g _ hq.2.2)).mp hf

theorem rebase_defectAxis (d : h.Defect) :
    (h.rebase ψ P hP hψP).defectAxis (h.rebaseDefectEquiv ψ P hP hψP d) = h.defectAxis d := by
  cases d <;> rfl

/-- Complete physical slices, including empty slots, are unchanged. -/
theorem rebase_sliceFaces (d : h.Defect) (v : Square) (j : Fin 3) :
    (h.rebase ψ P hP hψP).sliceFaces (h.rebaseDefectEquiv ψ P hP hψP d) v j = h.sliceFaces d v j := by
  unfold sliceFaces
  rw [h.rebase_coverFaces, h.rebase_defectAxis]

theorem rebase_sliceSlots (d : h.Defect) :
    (h.rebase ψ P hP hψP).sliceSlots (h.rebaseDefectEquiv ψ P hP hψP d) = h.sliceSlots d := by
  unfold sliceSlots
  rw [h.rebase_coverFaces, h.rebase_defectAxis]

theorem rebase_sliceTiles (d : h.Defect) (p : Square × Fin 3) :
    (h.rebase ψ P hP hψP).sliceTiles (h.rebaseDefectEquiv ψ P hP hψP d) p = h.sliceTiles d p := by
  unfold sliceTiles
  simp only [h.rebase_sliceFaces]

theorem rebase_retainedSlice (C : h.overlapGraph.ConnectedComponent) (L : ℝ)
    (d : h.Defect) (p : Square × Fin 3) :
    (h.rebase ψ P hP hψP).retainedSlice ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C)
      L (h.rebaseDefectEquiv ψ P hP hψP d) p ↔ h.retainedSlice C L d p := by
  unfold retainedSlice
  rw [h.rebase_sliceSlots, h.rebase_sliceTiles]
  apply and_congr_left
  intro _
  exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := h.rebaseGraphIso ψ P hP hψP) (v := d)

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

### `rebaseGraphIso`

```lean
def rebaseGraphIso: h.overlapGraph ≃g (h.rebase ψ P hP hψP).overlapGraph
```

### `rebase_componentFootprint`

```lean
theorem rebase_componentFootprint (C: h.overlapGraph.ConnectedComponent):
 (h.rebase ψ P hP hψP).componentFootprint
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentFootprint C
```

### `rebase_componentTiles`

```lean
theorem rebase_componentTiles (C: h.overlapGraph.ConnectedComponent):
 (h.rebase ψ P hP hψP).componentTiles
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentTiles C
```

### `rebase_defectExcess`

```lean
theorem rebase_defectExcess (d: h.Defect):
 (h.rebase ψ P hP hψP).defectExcess (h.rebaseDefectEquiv ψ P hP hψP d) = h.defectExcess d
```

### `rebase_componentExcess`

```lean
theorem rebase_componentExcess (C: h.overlapGraph.ConnectedComponent):
 (h.rebase ψ P hP hψP).componentExcess
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.componentExcess C
```

### `rebase_excess`

```lean
theorem rebase_excess:
 (h.rebase ψ P hP hψP).excess1 = h.excess1 ∧
 (h.rebase ψ P hP hψP).excess2 = h.excess2 ∧
 (h.rebase ψ P hP hψP).excess = h.excess
```

### `rebase_coverFaces`

```lean
theorem rebase_coverFaces (d: h.Defect):
 (h.rebase ψ P hP hψP).coverFaces (h.rebaseDefectEquiv ψ P hP hψP d) = h.coverFaces d
```

### `rebase_defectAxis`

```lean
theorem rebase_defectAxis (d: h.Defect):
 (h.rebase ψ P hP hψP).defectAxis (h.rebaseDefectEquiv ψ P hP hψP d) = h.defectAxis d
```

### `rebase_sliceFaces`

```lean
theorem rebase_sliceFaces (d: h.Defect) (v: Square) (j: Fin 3):
 (h.rebase ψ P hP hψP).sliceFaces (h.rebaseDefectEquiv ψ P hP hψP d) v j = h.sliceFaces d v j
```

### `rebase_sliceSlots`

```lean
theorem rebase_sliceSlots (d: h.Defect):
 (h.rebase ψ P hP hψP).sliceSlots (h.rebaseDefectEquiv ψ P hP hψP d) = h.sliceSlots d
```

### `rebase_sliceTiles`

```lean
theorem rebase_sliceTiles (d: h.Defect) (p: Square × Fin 3):
 (h.rebase ψ P hP hψP).sliceTiles (h.rebaseDefectEquiv ψ P hP hψP d) p = h.sliceTiles d p
```

### `rebase_retainedSlice`

```lean
theorem rebase_retainedSlice (C: h.overlapGraph.ConnectedComponent) (L: ℝ)
 (d: h.Defect) (p: Square × Fin 3):
 (h.rebase ψ P hP hψP).retainedSlice ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C)
 L (h.rebaseDefectEquiv ψ P hP hψP d) p ↔ h.retainedSlice C L d p
```

-/
