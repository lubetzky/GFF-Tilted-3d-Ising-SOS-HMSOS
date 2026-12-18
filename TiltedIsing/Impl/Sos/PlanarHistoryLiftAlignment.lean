-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftTests
public import TiltedIsing.Impl.Sos.PlanarHistoryRealizationCoefficient
public import TiltedIsing.Impl.Lozenge.GeometryPlanarLiftConnected

/-! # Aligning the physical lifts in arbitrary compatible planar references

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Connectedness fixes one common integral diagonal
shift for all tiles. After that shift the actual full oriented face masks
coincide, so the previously proved whole-fiber reference transport applies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The actual positive face of a reference's canonical tile lift belongs
to its full oriented reference-face carrier. -/
theorem planarHistory_canonicalFace_mem (φ : PlanarFootprintReference) (e : φ.tiling) :
    ((φ.face e).1, true) ∈ orientedReferenceFaces φ.spin := by
  refine ⟨?_, (φ.face e).2.1⟩
  change φ.spin (φ.face e).1.1 ≠ φ.spin ((φ.face e).1.1 + TiltedIsing.unitVec (φ.face e).1.2)
  rw [(φ.face e).2.1, (φ.face e).2.2]
  decide

/-- Compatible reference lifts of a connected finite pattern can be
aligned by one common physical diagonal translation, retaining all normals
and occupied-side labels in the full masks. -/
theorem planarHistory_commonLift_after_diagonalShift (φ ψ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected) :
    ∃ K : ℤ,
      {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
      {q ∈ orientedReferenceFaces (planarHistory_referenceShift (K, K, K) ψ).spin |
        SosFinitePlanarHistory.faceTile q ∈ Q} := by
  obtain ⟨K, hK⟩ := commonPattern_faceLift φ ψ Q hQφ hQψ hconn
  refine ⟨K, planarHistory_commonLift_of_face_containment φ
    (planarHistory_referenceShift (K, K, K) ψ) Q hQφ ?_⟩
  intro q hq
  let e : {e // e ∈ Q} := ⟨SosFinitePlanarHistory.faceTile q, hq.2⟩
  let a : φ.tiling := ⟨e.1, hQφ e.2⟩
  let b : ψ.tiling := ⟨e.1, hQψ e.2⟩
  have hqa : ((φ.face a).1, true) = q := planarHistory_faceTile_injective φ
    (planarHistory_canonicalFace_mem φ a) hq.1 (φ.face_edge a)
  have hbase : (ψ.face b).1.1 = q.1.1 + (K, K, K) := by
    have he := hK e
    change (ψ.face b).1.1 = (φ.face a).1.1 + (K, K, K) at he
    rw [congrArg (fun q : OrientedReferenceFace => q.1.1) hqa] at he
    exact he
  have hnormal : (ψ.face b).1.2 = q.1.2 :=
    (plaquetteEdge_eq_kernel _ _ _ _ (ψ.face_edge b)).1
  have hside : q.2 = true := (congrArg Prod.snd hqa).symm
  have he : sosLocalityFaceShift (K, K, K) q = ((ψ.face b).1, true) := by
    exact Prod.ext (Prod.ext hbase.symm hnormal.symm) hside
  change q ∈ orientedReferenceFaces (sosLocalitySpinShift (K, K, K) ψ.spin)
  rw [planarHistory_shift_referenceFaces]
  change sosLocalityFaceShift (K, K, K) q ∈ orientedReferenceFaces ψ.spin
  rw [he]
  exact planarHistory_canonicalFace_mem ψ b

/-- The translated reference contains exactly the same complete planar tiling. -/
theorem planarHistory_referenceShift_tiling_diagonal (K : ℤ) (φ : PlanarFootprintReference) :
    (planarHistory_referenceShift (K, K, K) φ).tiling = φ.tiling :=
  sosLocalitySpinShift_surfaceImage_diagonal K φ.spin

/-- Full reference independence of the literal planar history sums in
the source radius regime, including the separate actual thin and fat sums. -/
theorem sosPlanarEnlargedParts_reference_independent_of_radius
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected) :
    sosPlanarEnlargedCoefficientAt φ β Q = sosPlanarEnlargedCoefficientAt ψ β Q ∧
    sosPlanarEnlargedThinCoefficientAt φ β Q = sosPlanarEnlargedThinCoefficientAt ψ β Q ∧
    sosPlanarEnlargedFatCoefficientAt φ β Q = sosPlanarEnlargedFatCoefficientAt ψ β Q := by
  obtain ⟨K, hK⟩ := planarHistory_commonLift_after_diagonalShift φ ψ Q hQφ hQψ hconn
  have hQψ' : (Q : Set _) ⊆ (planarHistory_referenceShift (K, K, K) ψ).tiling := by
    rwa [planarHistory_referenceShift_tiling_diagonal]
  have hc := sosPlanarEnlargedParts_eq_of_commonLift φ (planarHistory_referenceShift (K, K, K) ψ)
    β hR Q hQφ hQψ' hK
  have hs := sosPlanarEnlargedParts_diagonalShift K ψ β Q
  exact ⟨hc.1.trans hs.1, hc.2.1.trans hs.2.1, hc.2.2.trans hs.2.2⟩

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

### `planarHistory_canonicalFace_mem`

```lean
theorem planarHistory_canonicalFace_mem (φ : PlanarFootprintReference) (e: φ.tiling):
 ((φ.face e).1, true) ∈ orientedReferenceFaces φ.spin
```

### `planarHistory_commonLift_after_diagonalShift`

```lean
theorem planarHistory_commonLift_after_diagonalShift (φ ψ : PlanarFootprintReference)
 (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hconn: (honeycomb.induce (triangleSupport Q: Set HexVertex)).Connected):
 ∃ K: ℤ,
 {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
 {q ∈ orientedReferenceFaces (planarHistory_referenceShift (K, K, K) ψ).spin |
 SosFinitePlanarHistory.faceTile q ∈ Q}
```

### `planarHistory_referenceShift_tiling_diagonal`

```lean
theorem planarHistory_referenceShift_tiling_diagonal (K: ℤ) (φ : PlanarFootprintReference):
 (planarHistory_referenceShift (K, K, K) φ).tiling = φ.tiling
```

### `sosPlanarEnlargedParts_reference_independent_of_radius`

```lean
theorem sosPlanarEnlargedParts_reference_independent_of_radius
 (φ ψ : PlanarFootprintReference) (β : ℝ) (hR: 2 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hconn: (honeycomb.induce (triangleSupport Q: Set HexVertex)).Connected):
 sosPlanarEnlargedCoefficientAt φ β Q = sosPlanarEnlargedCoefficientAt ψ β Q ∧
 sosPlanarEnlargedThinCoefficientAt φ β Q = sosPlanarEnlargedThinCoefficientAt ψ β Q ∧
 sosPlanarEnlargedFatCoefficientAt φ β Q = sosPlanarEnlargedFatCoefficientAt ψ β Q
```

-/
