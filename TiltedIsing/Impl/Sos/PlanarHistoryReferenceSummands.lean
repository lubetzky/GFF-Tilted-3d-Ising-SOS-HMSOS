-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEnlargement

/-! # Exact enlarged-history tests under planar reference transport

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Containment of every selected
tube in the common pattern is derived from the exact enlarged-union test.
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
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling) (β : ℝ)

/-- The actual enlarged overlap graphs agree for all contributing histories. -/
def rebaseEnlargedGraphIso_of_included (hi : h.summandIncluded β Q) :
    h.enlargedGraph β ≃g (h.rebase ψ P hP hψP).enlargedGraph β where
  toEquiv := (h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv
  map_rel_iff' := by
    have hsub (C : h.overlapGraph.ConnectedComponent) : h.selectedPattern β C ⊆ (Q : Set _) := by
      intro t ht
      have hm := Set.mem_iUnion.mpr ⟨C, ht⟩
      rwa [hi.2.2] at hm
    intro C D
    change ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C ≠
      (h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv D ∧
      ((h.rebase ψ P hP hψP).selectedPattern β
        ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv C) ∩
       (h.rebase ψ P hP hψP).selectedPattern β
        ((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv D)).Nonempty) ↔
      (C ≠ D ∧ (h.selectedPattern β C ∩ h.selectedPattern β D).Nonempty)
    rw [((h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv).injective.ne_iff,
      h.rebase_selectedPattern_of_subset ψ P hP hψP Q hQφ hQψ β C (hsub C),
      h.rebase_selectedPattern_of_subset ψ P hP hψP Q hQφ hQψ β D (hsub D)]

include hQφ hQψ in
/-- Exact union, enlarged connectedness and nonemptiness are all preserved;
there is no separately assumed witness-closure or carrier-test identity. -/
theorem rebase_summandIncluded (hi : h.summandIncluded β Q) :
    (h.rebase ψ P hP hψP).summandIncluded β Q := by
  let e := (h.rebaseGraphIso ψ P hP hψP).connectedComponentEquiv
  refine ⟨e.nonempty_congr.mp hi.1, ?_, ?_⟩
  · exact (h.rebaseEnlargedGraphIso_of_included ψ P hP hψP Q hQφ hQψ β hi).connected_iff.mp hi.2.1
  · rw [← e.surjective.iUnion_comp]
    dsimp only [e]
    have hsub (C : h.overlapGraph.ConnectedComponent) : h.selectedPattern β C ⊆ (Q : Set _) := by
      intro t ht
      have hm := Set.mem_iUnion.mpr ⟨C, ht⟩
      rwa [hi.2.2] at hm
    simp only [h.rebase_selectedPattern_of_subset ψ P hP hψP Q hQφ hQψ β _ (hsub _)]
    exact hi.2.2

end SosFinitePlanarHistory

/-- The exact source history test agrees under the two inverse reference
copying operations, including histories that do not contribute. -/
theorem planarHistory_patternHistoryEquiv_included_iff (φ ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace)
    (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin)
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling) (β : ℝ)
    (h : SosFinitePlanarPatternHistory φ P) :
    (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.summandIncluded β Q ↔
      h.1.summandIncluded β Q := by
  let e := planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ
  constructor
  · intro hi
    have hi' := (e h).1.rebase_summandIncluded φ P (e h).2 hPφ Q hQψ hQφ β hi
    change (e.symm (e h)).1.summandIncluded β Q at hi'
    simpa only [e.symm_apply_apply] using hi'
  · exact h.1.rebase_summandIncluded ψ P h.2 hPψ Q hQφ hQψ β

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

### `rebaseEnlargedGraphIso_of_included`

```lean
def rebaseEnlargedGraphIso_of_included (hi: h.summandIncluded β Q):
 h.enlargedGraph β ≃g (h.rebase ψ P hP hψP).enlargedGraph β
```

### `rebase_summandIncluded`

```lean
theorem rebase_summandIncluded (hi: h.summandIncluded β Q):
 (h.rebase ψ P hP hψP).summandIncluded β Q
```

### `planarHistory_patternHistoryEquiv_included_iff`

```lean
theorem planarHistory_patternHistoryEquiv_included_iff (φ ψ : PlanarFootprintReference)
 (P: Set OrientedReferenceFace)
 (hPφ : P ⊆ orientedReferenceFaces φ.spin) (hPψ : P ⊆ orientedReferenceFaces ψ.spin)
 (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling) (β : ℝ)
 (h: SosFinitePlanarPatternHistory φ P):
 (planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ h).1.summandIncluded β Q ↔
 h.1.summandIncluded β Q
```

-/
