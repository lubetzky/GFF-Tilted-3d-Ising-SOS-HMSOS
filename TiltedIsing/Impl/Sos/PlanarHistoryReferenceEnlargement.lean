-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEquiv

/-! # Deterministic enlargement under planar reference transport

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A tube closing inside a common finite pattern
has the same tiling closure in either reference. No closure identity is
assumed as a premise of a source statement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every actual ball-union core is open, including the empty core. -/
theorem planarHistory_ballUnion_isOpen (centers : Set DiagonalPoint) (R : ℝ) :
    IsOpen (triangularBallUnion centers R) := by
  have he : triangularBallUnion centers R = ⋃ c ∈ centers, triangularBall c R := by
    ext x
    simp only [triangularBallUnion, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [he]
  apply isOpen_iUnion
  intro c
  apply isOpen_iUnion
  intro _
  rw [← diagonalEuclidean_preimage_ball]
  exact Metric.isOpen_ball.preimage diagonalEuclideanEquiv.continuous

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- Retained slice tile unions agree before the tube closures are taken. -/
theorem rebase_retainedSliceTiles (C : h.overlapGraph.ConnectedComponent) (L : ℝ) :
    (h.rebase ψ P hP hψP).retainedSliceTiles
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) L = h.retainedSliceTiles C L := by
  let e := h.rebaseDefectEquiv ψ P hP hψP
  unfold retainedSliceTiles
  rw [← e.surjective.iUnion_comp]
  dsimp only [e]
  simp only [h.rebase_retainedSlice, h.rebase_sliceTiles]

/-- A retained tube whose closure is in a common finite pattern is the
same actual tiling closure in both reference tilings. -/
theorem rebase_sliceTube_of_subset (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (d : h.Defect) (p : Square × Fin 3) (R : ℝ)
    (hcl : h.sliceTube d p R ⊆ (Q : Set _)) :
    (h.rebase ψ P hP hψP).sliceTube (h.rebaseDefectEquiv ψ P hP hψP d) p R =
      h.sliceTube d p R := by
  unfold sliceTube
  rw [h.rebase_sliceTiles]
  exact tilingClosure_eq_of_subset_commonPattern φ.tiling ψ.tiling φ.isPerfectMatching
    ψ.isPerfectMatching Q hQφ hQψ _ (planarHistory_ballUnion_isOpen _ R) hcl

/-- Closing all retained tubes and adding the actual uncovered remainder
is preserved whenever the selected enlargement lies in a common pattern. -/
theorem rebase_sliceEnlargement_of_subset (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ)
    (hcl : h.sliceEnlargement C L R ⊆ (Q : Set _)) :
    (h.rebase ψ P hP hψP).sliceEnlargement
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) L R =
      h.sliceEnlargement C L R := by
  have hT :
      (⋃ d, ⋃ p, ⋃ (_ : (h.rebase ψ P hP hψP).retainedSlice
        ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) L d p),
        (h.rebase ψ P hP hψP).sliceTube d p R) =
      ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R := by
    let e := h.rebaseDefectEquiv ψ P hP hψP
    rw [← e.surjective.iUnion_comp]
    dsimp only [e]
    simp only [h.rebase_retainedSlice]
    apply Set.iUnion_congr
    intro d
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro hd
    apply h.rebase_sliceTube_of_subset ψ P hP hψP Q hQφ hQψ d p R
    intro t ht
    exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
      ⟨p, Set.mem_iUnion.mpr ⟨hd, ht⟩⟩⟩))
  unfold sliceEnlargement
  rw [hT, h.rebase_componentTiles, h.rebase_retainedSliceTiles]

/-- Both high- and low-excess selected patterns agree whenever the source
pattern lies in a common reference patch. -/
theorem rebase_selectedPattern_of_subset (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (β : ℝ) (C : h.overlapGraph.ConnectedComponent)
    (hcl : h.selectedPattern β C ⊆ (Q : Set _)) :
    (h.rebase ψ P hP hψP).selectedPattern β
      ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.selectedPattern β C := by
  unfold selectedPattern
  rw [h.rebase_componentTiles, h.rebase_componentExcess]
  by_cases hh : ((h.componentTiles C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C
  · simp only [hh, ite_true]
  · simp only [hh, ite_false]
    apply h.rebase_sliceEnlargement_of_subset ψ P hP hψP Q hQφ hQψ C
      (historyLength β) (historyRadius β)
    simpa only [selectedPattern, hh, ite_false] using hcl

/-- The physical high-excess mass, hence the source thin/fat label, is
preserved even before imposing the exact enlarged-union condition. -/
theorem rebase_highExcessMass (β : ℝ) :
    (h.rebase ψ P hP hψP).highExcessMass β = h.highExcessMass β := by
  let e := (h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv
  unfold highExcessMass
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro C _
  rw [h.rebase_componentTiles, h.rebase_componentExcess]

theorem rebase_summandThin (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    (h.rebase ψ P hP hψP).summandThin β Q ↔ h.summandThin β Q := by
  unfold summandThin
  rw [h.rebase_highExcessMass]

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

### `planarHistory_ballUnion_isOpen`

```lean
theorem planarHistory_ballUnion_isOpen (centers: Set DiagonalPoint) (R: ℝ):
 IsOpen (triangularBallUnion centers R)
```

### `rebase_retainedSliceTiles`

```lean
theorem rebase_retainedSliceTiles (C: h.overlapGraph.ConnectedComponent) (L: ℝ):
 (h.rebase ψ P hP hψP).retainedSliceTiles
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) L = h.retainedSliceTiles C L
```

### `rebase_sliceTube_of_subset`

```lean
theorem rebase_sliceTube_of_subset (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (d: h.Defect) (p: Square × Fin 3) (R: ℝ)
 (hcl: h.sliceTube d p R ⊆ (Q: Set _)):
 (h.rebase ψ P hP hψP).sliceTube (h.rebaseDefectEquiv ψ P hP hψP d) p R =
 h.sliceTube d p R
```

### `rebase_sliceEnlargement_of_subset`

```lean
theorem rebase_sliceEnlargement_of_subset (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (C: h.overlapGraph.ConnectedComponent) (L R: ℝ)
 (hcl: h.sliceEnlargement C L R ⊆ (Q: Set _)):
 (h.rebase ψ P hP hψP).sliceEnlargement
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) L R =
 h.sliceEnlargement C L R
```

### `rebase_selectedPattern_of_subset`

```lean
theorem rebase_selectedPattern_of_subset (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (β : ℝ) (C: h.overlapGraph.ConnectedComponent)
 (hcl: h.selectedPattern β C ⊆ (Q: Set _)):
 (h.rebase ψ P hP hψP).selectedPattern β
 ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) = h.selectedPattern β C
```

### `rebase_highExcessMass`

```lean
theorem rebase_highExcessMass (β : ℝ):
 (h.rebase ψ P hP hψP).highExcessMass β = h.highExcessMass β
```

### `rebase_summandThin`

```lean
theorem rebase_summandThin (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 (h.rebase ψ P hP hψP).summandThin β Q ↔ h.summandThin β Q
```

-/
