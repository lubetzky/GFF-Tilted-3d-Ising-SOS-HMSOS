-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiftAlignment

/-! # Actual contributing-history equivalences for arbitrary planar references

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Restrict by exhaustive carried
footprint containment, apply the proved whole-family reference equivalence,
and remove the common diagonal lift shift. References and realization
witnesses never enter the history counting carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The literal contributing histories, without window or realization labels. -/
abbrev SosPlanarContributingHistory (φ : PlanarFootprintReference) (β : ℝ)
    (Q : Finset (HexVertex × HexVertex)) :=
  {h : SosFinitePlanarHistory φ // h.summandIncluded β Q}

/-- Exhaustive footprint confinement inserts only a proof into the history,
so restricting the contributing carrier does not introduce multiplicity. -/
def planarHistory_contributingPatternEquiv (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (P : Set OrientedReferenceFace)
    (hP : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆ P) :
    SosPlanarContributingHistory φ β Q ≃
      {h : SosFinitePlanarPatternHistory φ P // h.1.summandIncluded β Q} where
  toFun h := ⟨⟨h.1, fun d => (h.1.assignedFootprint_subset_of_summandIncluded β hR Q h.2 d).trans hP⟩, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _ := rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

/-- Actual contributing histories are equivalent across a common physical
lift, by the proved whole-fiber, whole-family reference transport. -/
def planarHistory_contributingCommonLiftEquiv (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hlift : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
      {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}) :
    SosPlanarContributingHistory φ β Q ≃ SosPlanarContributingHistory ψ β Q := by
  let P := {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
  have hPφ : P ⊆ orientedReferenceFaces φ.spin := fun _ hq => hq.1
  have hPψ : P ⊆ orientedReferenceFaces ψ.spin := fun q hq => ((Set.ext_iff.mp hlift q).mp hq).1
  let eφ := planarHistory_contributingPatternEquiv φ β hR Q P (fun _ hq => hq)
  let eψ := planarHistory_contributingPatternEquiv ψ β hR Q P (by rw [← hlift])
  let e := planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ
  exact eφ.trans ((e.subtypeEquiv (fun h =>
    (planarHistory_patternHistoryEquiv_included_iff φ ψ P hPφ hPψ Q hQφ hQψ β h).symm)).trans eψ.symm)

/-- The common-lift equivalence preserves the actual two physical stage
energies and the separate source thin/fat test, with no transport premise. -/
theorem planarHistory_contributingCommonLiftEquiv_data (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hlift : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
      {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q})
    (h : SosPlanarContributingHistory φ β Q) :
    (planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.excess1 = h.1.excess1 ∧
    (planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.excess2 = h.1.excess2 ∧
    ((planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.summandThin β Q ↔
      h.1.summandThin β Q) := by
  let P := {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
  have hPφ : P ⊆ orientedReferenceFaces φ.spin := fun _ hq => hq.1
  have hPψ : P ⊆ orientedReferenceFaces ψ.spin := fun q hq => ((Set.ext_iff.mp hlift q).mp hq).1
  have hf : ∀ d, h.1.assignedFootprint d ⊆ P :=
    h.1.assignedFootprint_subset_of_summandIncluded β hR Q h.2
  have he := planarHistory_patternHistoryEquiv_excess φ ψ P hPφ hPψ ⟨h.1, hf⟩
  exact ⟨he.1, he.2.1, h.1.rebase_summandThin ψ P hf hPψ β Q⟩

/-- A complete weight-preserving contributing-history equivalence for any
two compatible planar references containing a connected pattern, in the
source radius regime. Auxiliary physical lift choices are removed by an
actual inverse diagonal translation of histories. -/
def planarHistory_contributingReferenceEquiv_of_radius
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected) :
    SosPlanarContributingHistory φ β Q ≃ SosPlanarContributingHistory ψ β Q := by
  let K := Classical.choose (planarHistory_commonLift_after_diagonalShift φ ψ Q hQφ hQψ hconn)
  have hK := Classical.choose_spec (planarHistory_commonLift_after_diagonalShift φ ψ Q hQφ hQψ hconn)
  have hQψ' : (Q : Set _) ⊆ (planarHistory_referenceShift (K, K, K) ψ).tiling := by
    rwa [planarHistory_referenceShift_tiling_diagonal]
  exact (planarHistory_contributingCommonLiftEquiv φ (planarHistory_referenceShift (K, K, K) ψ)
    β hR Q hQφ hQψ' hK).trans (planarHistory_shift_contributingEquiv K ψ β Q).symm

/-- Full reference well-definedness is induced by the actual history
bijection preserving both stage energies and thin/fat labels. -/
theorem planarHistory_contributingReferenceEquiv_data_of_radius
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected)
    (h : SosPlanarContributingHistory φ β Q) :
    (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.excess1 = h.1.excess1 ∧
    (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.excess2 = h.1.excess2 ∧
    ((planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.summandThin β Q ↔
      h.1.summandThin β Q) := by
  let K := Classical.choose (planarHistory_commonLift_after_diagonalShift φ ψ Q hQφ hQψ hconn)
  have hK := Classical.choose_spec (planarHistory_commonLift_after_diagonalShift φ ψ Q hQφ hQψ hconn)
  have hQψ' : (Q : Set _) ⊆ (planarHistory_referenceShift (K, K, K) ψ).tiling := by
    rwa [planarHistory_referenceShift_tiling_diagonal]
  let e := planarHistory_contributingCommonLiftEquiv φ (planarHistory_referenceShift (K, K, K) ψ)
    β hR Q hQφ hQψ' hK
  let s := planarHistory_shift_contributingEquiv K ψ β Q
  have he := planarHistory_contributingCommonLiftEquiv_data φ (planarHistory_referenceShift (K, K, K) ψ)
    β hR Q hQφ hQψ' hK h
  have hs := planarHistory_shift_contributingEquiv_data K ψ β Q (s.symm (e h))
  change (s (s.symm (e h))).1.excess1 = _ ∧ (s (s.symm (e h))).1.excess2 = _ ∧
    ((s (s.symm (e h))).1.summandThin β Q ↔ _) at hs
  rw [s.apply_symm_apply] at hs
  exact ⟨hs.1.symm.trans he.1, hs.2.1.symm.trans he.2.1, hs.2.2.symm.trans he.2.2⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual finite-history transport

The statements below are verbatim in their enclosing namespace and
section-variable context. They are proved construction declarations;
source thresholds and source-node quantifiers are not replaced by helper
embedding hypotheses.

* `φ`, `ψ` are actual ended monotone planar references. `Q`, `P.tiles`
 denote the finite lozenge pattern. `hQφ`, `hQψ`, `hφ` place it in the
 containing tilings; `hconn` or `P.connected` is exactly connectedness
 of the induced honeycomb graph on its complete triangle support.
* `h`, `a`, `g`, `d`, `C` are actual complete histories, actual unordered
 stage members and actual carried-overlap components. Window and
 realization witnesses are absent from their counting carrier.
* `hR` is the source scale regime `2 ≤ historyRadius β`. Declarations
 named `of_radius` explicitly expose that construction regime. `hL`
 is the source long-row regime when comparing retained periodic rows.
* Finite windows and transverse embedding records are helper construction
 data; they are to be obtained smallness for the source node.
* `K` is the one integral diagonal displacement of a connected lifted
 pattern. `v` is a general physical translation; owner and transverse-slot
 displacements retain each actual sorting axis and face normal.
* `L`, `U`, `hbox` express the coordinate bounding box of actual
 prescribed physical reference faces. `hP` bounds complete assigned
 footprints. Intermediate normal dots and retained state orders supply
 the quantitative sandwiches; their conclusions bound actual changes.
* Every component-energy conclusion uses the physical isolated bond
 sums and the actual intermediate inner reference. Every slice/tube
 conclusion retains the full interval, center carrier and positive-area
 closure. Exact unions remove repeated incidences only at the set level.
* `summandIncluded` is exactly the nonempty connected enlarged graph
 with prescribed exact union. `summandThin` is exactly the source
 high-excess mass threshold, and fat is its complement.
* `SosPlanarHistoryPattern.extendable` is a property, not another
 reference counting label. `sosPlanarEnlargedParts` evaluates the
 literal full/thin/fat history sums in one auxiliary containing reference;
 `eq_literal` and `historyEquiv_data` eliminate that reference choice.

### `planarHistory_contributingPatternEquiv`

```lean
def planarHistory_contributingPatternEquiv (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (P: Set OrientedReferenceFace)
 (hP: {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆ P):
 SosPlanarContributingHistory φ β Q ≃
 {h: SosFinitePlanarPatternHistory φ P // h.1.summandIncluded β Q}
```

### `planarHistory_contributingCommonLiftEquiv`

```lean
def planarHistory_contributingCommonLiftEquiv (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hlift: {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
 {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}):
 SosPlanarContributingHistory φ β Q ≃ SosPlanarContributingHistory ψ β Q
```

### `planarHistory_contributingCommonLiftEquiv_data`

```lean
theorem planarHistory_contributingCommonLiftEquiv_data (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hlift: {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
 {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q})
 (h: SosPlanarContributingHistory φ β Q):
 (planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.excess1 = h.1.excess1 ∧
 (planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.excess2 = h.1.excess2 ∧
 ((planarHistory_contributingCommonLiftEquiv φ ψ β hR Q hQφ hQψ hlift h).1.summandThin β Q ↔
 h.1.summandThin β Q)
```

### `planarHistory_contributingReferenceEquiv_of_radius`

```lean
def planarHistory_contributingReferenceEquiv_of_radius
 (φ ψ : PlanarFootprintReference) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hconn: (honeycomb.induce (triangleSupport Q: Set HexVertex)).Connected):
 SosPlanarContributingHistory φ β Q ≃ SosPlanarContributingHistory ψ β Q
```

### `planarHistory_contributingReferenceEquiv_data_of_radius`

```lean
theorem planarHistory_contributingReferenceEquiv_data_of_radius
 (φ ψ : PlanarFootprintReference) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hconn: (honeycomb.induce (triangleSupport Q: Set HexVertex)).Connected)
 (h: SosPlanarContributingHistory φ β Q):
 (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.excess1 = h.1.excess1 ∧
 (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.excess2 = h.1.excess2 ∧
 ((planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR Q hQφ hQψ hconn h).1.summandThin β Q ↔
 h.1.summandThin β Q)
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPlanarContributingHistory`

```lean
abbrev SosPlanarContributingHistory (φ : PlanarFootprintReference) (β : ℝ)
    (Q : Finset (HexVertex × HexVertex))
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
