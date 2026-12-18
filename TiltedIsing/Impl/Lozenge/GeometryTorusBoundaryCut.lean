-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTorusCutPeriods
import Mathlib.Tactic

/-! # A torus cut with small boundary loss

`lem:torus-entropy-patches#boundary-cut`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
The cut is uniformly translated in the actual period parallelogram;
vertices use centroids of the honeycomb triangles. Winding supports
and the full torus are included. No fatness is needed for this cut estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open Set MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A lift of a quotient honeycomb vertex to its triangle centroid. -/
def torusCutVertexLift (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) : DiagonalPoint :=
  triangleCenter (quotientHexRepresentative (rgPeriodLattice T.basis) v)

/-- Vertices lost near a translated fundamental-parallelogram cut,
the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. The neighborhood uses the actual diagonal Euclidean metric. -/
def torusCutLostVertices (T : RGTorusShape) (τ : TorusCutPhase) (L : ℝ)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    Finset (QuotientHexVertex (rgPeriodLattice T.basis)) :=
  S.filter fun v => torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L

/-- Different lifts of one quotient vertex give the same boundary test. -/
theorem torusCutBoundaryLayer_quotient_eq (B : RGPeriodBasis)
    (v w : HexVertex) (he : quotientHex (rgPeriodLattice B) v =
      quotientHex (rgPeriodLattice B) w) (τ : TorusCutPhase) (L : ℝ) :
    triangleCenter v ∈ torusCutBoundaryLayer B τ L ↔
      triangleCenter w ∈ torusCutBoundaryLayer B τ L := by
  obtain ⟨hp,hcolor⟩ := (quotientHex_eq_iff _ _ _).mp he
  have hc : triangleCenter v = triangleCenter w + realHex (v.1-w.1) := by
    simp only [triangleCenter, hcolor]
    ext <;> simp [latticePoint, realHex] <;> split_ifs <;> simp <;> ring
  rw [hc, torusCutBoundaryLayer_add_period B (v.1-w.1) hp]

/-- `lem:torus-entropy-patches#boundary-cut`: a uniformly translated cut
loses each vertex with probability at most CL/n, and some cut loses at most
(CL/n)|S| vertices (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). The sole geometric constant depends
only on bounded shape. There is no restriction on the topology of S. -/
theorem torusEntropyPatches_boundaryCut :
    ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
    ∀ L : ℝ, 0 ≤ L →
    (∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      torusCutMeasure {τ | torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L} ≤
        ENNReal.ofReal (C*L/(T.scale:ℝ))) ∧
    (∀ S : Finset (QuotientHexVertex (rgPeriodLattice T.basis)),
      ∃ τ : TorusCutPhase,
        ((torusCutLostVertices T τ L S).card : ℝ) ≤ C*L/(T.scale:ℝ)*S.card) := by
  intro H hH
  refine ⟨12*H, by positivity, ?_⟩
  intro T hshape L hL
  let δ := 3*H*L/(T.scale:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have he : 4*δ = (12*H)*L/(T.scale:ℝ) := by dsimp [δ]; ring
  have hsub (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      {τ | torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L} ⊆
        torusCutStrips (torusCutPointPhase T.basis (torusCutVertexLift T v)) δ := by
    intro τ hτ
    exact torusCutBoundaryLayer_subset_strips T H L hH.le hshape τ _ hτ
  constructor
  · intro v
    exact ((measure_mono (hsub v)).trans (torusCutStrips_measure_le _ δ)).trans_eq
      (congrArg ENNReal.ofReal he)
  · intro S
    obtain ⟨τ,hτ⟩ := torusCutStrips_some_cut S
      (fun v => torusCutPointPhase T.basis (torusCutVertexLift T v)) δ hδ
    refine ⟨τ, ?_⟩
    have hc : (torusCutLostVertices T τ L S).card ≤
        (S.filter fun v => τ ∈ torusCutStrips
          (torusCutPointPhase T.basis (torusCutVertexLift T v)) δ).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hvS,hv⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvS,hsub v hv⟩
    have hc' : ((torusCutLostVertices T τ L S).card:ℝ) ≤
        ((S.filter fun v => τ ∈ torusCutStrips
          (torusCutPointPhase T.basis (torusCutVertexLift T v)) δ).card:ℝ) := by
      exact_mod_cast hc
    simpa only [he] using hc'.trans hτ

end
end TiltedIsing.Impl.Lozenge

/-!
## `lem:torus-entropy-patches#boundary-cut`

```lean
theorem torusEntropyPatches_boundaryCut :
    ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
    ∀ L : ℝ, 0 ≤ L →
    (∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      torusCutMeasure {τ | torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L} ≤
        ENNReal.ofReal (C*L/(T.scale:ℝ))) ∧
    (∀ S : Finset (QuotientHexVertex (rgPeriodLattice T.basis)),
      ∃ τ : TorusCutPhase,
        ((torusCutLostVertices T τ L S).card : ℝ) ≤ C*L/(T.scale:ℝ)*S.card)
```

* Bounded-shape constant fixed in the RG setting: `H`, `hH`, and the
  existing `rgTorusShapeNorm T ≤ H` condition from `def:rg-admissible`.
* Constant uniform over allowed tori and patch parameters: `∃ C` precedes
  `∀ T`, `∀ L`, every vertex and every support. The proof chooses C = 12H.
* Scale n: `T.scale`; patch width L: `L ≥ 0`.
* Uniformly translated fundamental parallelogram: `TorusCutPhase` with
  `torusCutMeasure`, the product of normalized Haar measures of the two
  inverse-period coordinates. The inverse equations in `RGPeriodBasis`
  identify these phases with translates modulo the actual period lattice.
* Boundary neighborhood: `torusCutBoundaryLayer`, Euclidean distance in
  the diagonal plane to all translates of the cut's boundary lines.
  `torusCutBoundaryLayer_quotient_eq` proves independence of the chosen lift.
* Every vertex has loss probability at most CL/n: the first conjunct.
* Every finite support S: `∀ S`, without contractibility or properness assumptions.
* Some cut loses at most (CL/n)|S| vertices: the last existential inequality.
* Removing these vertices leaves all remaining vertices farther than L
  from the cut boundary, by the definition of `torusCutLostVertices`.
  Placement of entropy patches is the subsequent coverage step; this node
  supplies its additional cut loss, without assuming an entropy estimate.
-/

/-!

Statements: `eq:switching-covariance` (`TypeGas.switchingCovariance`),
`lem:deletion#state-version` (`TypeGas.deletion_stateVersion`), and
`lem:torus-entropy-patches#boundary-cut` (`torusEntropyPatches_boundaryCut`).
Their verbatim statements and source-clause mappings are in the
respective node modules.

Approach: delete one full internal type, inject the occurrence families
into all compatible families, factor its exact activity and normalize.
For the cut, average over product Haar phases of the inverse period
coordinates. Each circular strip has measure at most twice its width.
The triangular distance comparison and bounded inverse matrix give
strip width `3HL/n`, hence `C = 12H`. The inverse equations prove that the
phases vanish on the actual integer period lattice, and boundary tests
are invariant under changing the covering-plane lift. All supports,
including noncontractible supports and the entire torus, are allowed.

The full `lem:torus-entropy-patches` is `torusEntropyPatchesNode_of_paritySignInput`
(`TorusEntropyPatchesNode.lean`), whose proof uses the area-averaged cut of
`TorusEntropyPatches.lean`. The cut of this module, `torusEntropyPatches_boundaryCut`, is used in
`TorusEntropyPatches.lean` and `TorusFatTransformationCoverage.lean`. -/
