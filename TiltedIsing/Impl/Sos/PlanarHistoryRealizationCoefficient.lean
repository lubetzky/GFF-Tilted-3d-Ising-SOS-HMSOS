-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceCoefficient
public import TiltedIsing.Impl.Sos.PlanarHistoryPatternRealization

/-! # Literal planar coefficients and auxiliary periodic references

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Realizing the finite physical face data gives
exactly the same literal planar history sums; no stabilization by a
choice of torus is used as the definition.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Containing every physical face of a pattern already identifies its
entire physical lift, by injectivity of reference-face projection. -/
theorem planarHistory_commonLift_of_face_containment (φ ψ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex)) (hQφ : (Q : Set _) ⊆ φ.tiling)
    (hφψ : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆
      orientedReferenceFaces ψ.spin) :
    {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
      {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} := by
  ext q
  constructor
  · intro hq
    exact ⟨hφψ hq, hq.2⟩
  · intro hq
    obtain ⟨p, hp⟩ := hQφ hq.2
    let r : OrientedReferenceFace := (p.1, true)
    have hrφ : r ∈ orientedReferenceFaces φ.spin := by
      refine ⟨?_, p.2.1⟩
      change φ.spin p.1.1 ≠ φ.spin (p.1.1 + TiltedIsing.unitVec p.1.2)
      rw [p.2.1, p.2.2]
      decide
    have hrQ : SosFinitePlanarHistory.faceTile r ∈ Q := by
      change surfacePlaquetteEdge φ.spin p ∈ Q
      rw [hp]
      exact hq.2
    have hrψ := hφψ ⟨hrφ, hrQ⟩
    have he : r = q := planarHistory_faceTile_injective ψ hrψ hq.1 hp
    exact ⟨he ▸ hrφ, hq.2⟩

/-- Endpoint agreement on a finite physical face set supplies precisely
its full oriented-face containment, with no local-test premise. -/
theorem planarHistory_face_containment_of_endpoints (φ ψ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex))
    (he : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ψ.spin q.1.1 = φ.spin q.1.1 ∧
      ψ.spin (q.1.1 + TiltedIsing.unitVec q.1.2) = φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2)) :
    {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆
      orientedReferenceFaces ψ.spin := by
  intro q hq
  exact (planarHistory_orientedFace_iff_of_endpoint_eq ψ.spin φ.spin q
    (he q hq).1 (he q hq).2).mpr hq.1

/-- Every literal planar coefficient and both source parts are realized,
without changing their values, by the planar lift of an actual admissible
periodic reference at arbitrarily large auxiliary sizes. -/
theorem planarHistory_literal_periodicReference_realization
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex)) (hQφ : (Q : Set _) ⊆ φ.tiling)
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1),
        (∀ c ∈ W, ψ.1 c = φ.spin c) ∧
        (Q : Set _) ⊆ (planarHistory_reference ψ hψ).tiling ∧
        sosPlanarEnlargedCoefficientAt φ β Q =
          sosPlanarEnlargedCoefficientAt (planarHistory_reference ψ hψ) β Q ∧
        sosPlanarEnlargedThinCoefficientAt φ β Q =
          sosPlanarEnlargedThinCoefficientAt (planarHistory_reference ψ hψ) β Q ∧
        sosPlanarEnlargedFatCoefficientAt φ β Q =
          sosPlanarEnlargedFatCoefficientAt (planarHistory_reference ψ hψ) β Q := by
  let A := (planarHistory_patternFaces_finite φ Q).toFinset
  let endpoints : Finset Cube := A.biUnion (fun q => {q.1.1, q.1.1 + TiltedIsing.unitVec q.1.2})
  obtain ⟨N₀, hN₀⟩ := planarHistory_pattern_realization φ Q hQφ (W ∪ endpoints)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨ψ, hψ, he, hQψ⟩ := hN₀ N hN
  have hends : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ψ.1 q.1.1 = φ.spin q.1.1 ∧
      ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) = φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    intro q hq
    have hqA : q ∈ A := (planarHistory_patternFaces_finite φ Q).mem_toFinset.mpr hq
    exact ⟨he _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqA, by simp⟩)),
      he _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqA, by simp⟩))⟩
  have hmask := planarHistory_face_containment_of_endpoints φ (planarHistory_reference ψ hψ) Q hends
  have hlift := planarHistory_commonLift_of_face_containment φ (planarHistory_reference ψ hψ) Q hQφ hmask
  have hparts := sosPlanarEnlargedParts_eq_of_commonLift φ (planarHistory_reference ψ hψ)
    β hR Q hQφ hQψ hlift
  exact ⟨ψ, hψ, (fun c hc => he c (Finset.mem_union_left _ hc)), hQψ, hparts⟩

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

### `planarHistory_commonLift_of_face_containment`

```lean
theorem planarHistory_commonLift_of_face_containment (φ ψ : PlanarFootprintReference)
 (Q: Finset (HexVertex × HexVertex)) (hQφ : (Q: Set _) ⊆ φ.tiling)
 (hφψ : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆
 orientedReferenceFaces ψ.spin):
 {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
 {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
```

### `planarHistory_face_containment_of_endpoints`

```lean
theorem planarHistory_face_containment_of_endpoints (φ ψ : PlanarFootprintReference)
 (Q: Finset (HexVertex × HexVertex))
 (he: ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
 ψ.spin q.1.1 = φ.spin q.1.1 ∧
 ψ.spin (q.1.1 + TiltedIsing.unitVec q.1.2) = φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2)):
 {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆
 orientedReferenceFaces ψ.spin
```

### `planarHistory_literal_periodicReference_realization`

```lean
theorem planarHistory_literal_periodicReference_realization
 (φ : PlanarFootprintReference) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex)) (hQφ : (Q: Set _) ⊆ φ.tiling)
 (W: Finset Cube):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1),
 (∀ c ∈ W, ψ.1 c = φ.spin c) ∧
 (Q: Set _) ⊆ (planarHistory_reference ψ hψ).tiling ∧
 sosPlanarEnlargedCoefficientAt φ β Q =
 sosPlanarEnlargedCoefficientAt (planarHistory_reference ψ hψ) β Q ∧
 sosPlanarEnlargedThinCoefficientAt φ β Q =
 sosPlanarEnlargedThinCoefficientAt (planarHistory_reference ψ hψ) β Q ∧
 sosPlanarEnlargedFatCoefficientAt φ β Q =
 sosPlanarEnlargedFatCoefficientAt (planarHistory_reference ψ hψ) β Q
```

-/
