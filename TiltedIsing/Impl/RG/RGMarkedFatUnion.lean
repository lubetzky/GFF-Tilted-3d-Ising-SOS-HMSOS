-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedFatSupportCount
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
public import TiltedIsing.Impl.RG.TorusEntropyPatches

/-!
# Fatness of a union of fat patterns and a thin remainder on the RG carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`] (the merged support of the `fat` allocation is `(ε', R')`-fat; the source proves it
with the ball-core boundary-layer estimate for the unions of the constituents' cores). On the
quotient torus the fatness of a pattern is the decomposition of its covered region into a union of
balls of radius `r` and a boundary part of small area (`rgIsFatTorus`). Hence the union of fat
patterns together with a remainder of small relative area is fat with the summed boundary area: the
balls of the constituents form a union of balls, and the boundary parts add. The areas are compared
with the number of lozenges: a pattern of `s` lozenges covers area at most `(1/√3) 2 s`
(each lozenge covers two triangles of area at most `1/√3`), and a matching of `s` lozenges covers area
at least `(1/√3)(1/16) s` (disjoint insets, one at each black endpoint).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge MeasureTheory

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The region covered by a finite family of quotient edge orbits (the body of
`rgTorusCoveredRegion`). -/
def rgEdgesRegion (T : RGTorusShape) (E : Finset (RGTorusEdgeOrbit T)) : Set (RGTorusPlane T) :=
  {x | ∃ e ∈ E, ∃ p : HexCoord,
    quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
    x ∈ rgTorusProjection T ''
      lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)}

theorem rgTorusCoveredRegion_eq_edgesRegion (T : RGTorusShape) (P : RGTorusPattern T) :
    rgTorusCoveredRegion T P = rgEdgesRegion T P.1 := rfl

theorem rgEdgesRegion_union (T : RGTorusShape) (E E' : Finset (RGTorusEdgeOrbit T)) :
    rgEdgesRegion T (E ∪ E') = rgEdgesRegion T E ∪ rgEdgesRegion T E' := by
  ext x
  simp only [rgEdgesRegion, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨e, he | he, h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, Or.inl he, h⟩
    · exact ⟨e, Or.inr he, h⟩

theorem rgEdgesRegion_biUnion {ι : Type*} (T : RGTorusShape) (S : Finset ι)
    (f : ι → Finset (RGTorusEdgeOrbit T)) :
    rgEdgesRegion T (S.biUnion f) = ⋃ i ∈ S, rgEdgesRegion T (f i) := by
  ext x
  simp only [rgEdgesRegion, Finset.mem_biUnion, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨e, ⟨i, hi, he⟩, h⟩
    exact ⟨i, hi, e, he, h⟩
  · rintro ⟨i, hi, e, he, h⟩
    exact ⟨e, ⟨i, hi, he⟩, h⟩

/-- Every point of the region of `E` lies in the quotient cell of a triangle of `E`. -/
theorem rgEdgesRegion_subset_cells (T : RGTorusShape) (E : Finset (RGTorusEdgeOrbit T)) :
    rgEdgesRegion T E ⊆
      ⋃ v ∈ ((rgTorusEdgeFamilySupport E : Finset _) : Set _), rgTorusTriangleCell T v := by
  rintro x ⟨e, he, p, hp, y, hy, rfl⟩
  have hb : quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 := hp
  have hwhite : quotientHex (rgPeriodLattice T.basis) (lozengeNeighbor (blackVertex p) e.2) =
      rgTorusEdgeWhiteEndpoint e := by
    unfold rgTorusEdgeWhiteEndpoint
    rw [← hb, quotientNeighbor_mk]
  have hcell (v : HexVertex) (w : QuotientHexVertex (rgPeriodLattice T.basis))
      (hv : quotientHex (rgPeriodLattice T.basis) v = w) (z : DiagonalPoint)
      (hz : z ∈ triangleRegion v) : rgTorusProjection T z ∈ rgTorusTriangleCell T w := by
    unfold rgTorusTriangleCell
    rw [← rgTorusProjection_triangleRegion_eq_of_quotientHex_eq T
      (u := v) (v := (quotientHexRepresentative (rgPeriodLattice T.basis) w))
      (by rw [quotientHexRepresentative_spec, hv])]
    exact ⟨z, hz, rfl⟩
  rcases hy with hy | hy
  · refine Set.mem_iUnion₂.mpr ⟨e.1.1, ?_, hcell _ _ hb y hy⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩)
  · refine Set.mem_iUnion₂.mpr ⟨rgTorusEdgeWhiteEndpoint e, ?_, hcell _ _ hwhite y hy⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩)

/-- A family of `s` lozenges covers area at most `(1/√3) 2 s`. -/
theorem rgEdgesRegion_area_le (T : RGTorusShape) (E : Finset (RGTorusEdgeOrbit T)) :
    rgTorusArea T (rgEdgesRegion T E) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (E.card : ENNReal)) := by
  refine (rgTorusArea_mono T (rgEdgesRegion_subset_cells T E)).trans ?_
  refine (rgTorusArea_triangleCellUnion_le T (rgTorusEdgeFamilySupport E)).trans ?_
  gcongr
  exact_mod_cast rgTorusEdgeFamilySupport_card_le E

/-- A matching of `s` lozenges covers area at least `(1/√3)(1/16) s`. -/
theorem rgEdgesRegion_area_ge (T : RGTorusShape) (E : Finset (RGTorusEdgeOrbit T))
    (hE : IsRGTorusEdgeMatching E) :
    ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * (E.card : ENNReal) ≤
      rgTorusArea T (rgEdgesRegion T E) := by
  classical
  let V : Finset (QuotientHexVertex (rgPeriodLattice T.basis)) := E.image (fun e => e.1.1)
  have hVcard : V.card = E.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf hef
    by_contra hne
    have hd := hE e he f hf hne
    have h1 : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by simp [rgTorusEdgeOrbitSupport]
    have h2 : e.1.1 ∈ rgTorusEdgeOrbitSupport f := by
      have : f.1.1 ∈ rgTorusEdgeOrbitSupport f := by simp [rgTorusEdgeOrbitSupport]
      simpa [hef] using this
    exact Finset.disjoint_left.mp hd h1 h2
  have hsub : rgTorusVertexInsetUnion T V ⊆ rgEdgesRegion T E := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    let q := quotientHexRepresentative (rgPeriodLattice T.basis) e.1.1
    have hspec := quotientHexRepresentative_spec (rgPeriodLattice T.basis) e.1.1
    have hq2 : q.2 = true := (congrArg Prod.snd hspec).trans e.1.2
    have hqb : q = blackVertex q.1 := Prod.ext rfl (by simp [blackVertex, hq2])
    refine ⟨e, he, q.1, ?_, ?_⟩
    · rw [← hspec]
      congr 1
      exact hqb.symm
    · refine ⟨z, ?_, rfl⟩
      have hzt : z ∈ triangleRegion q := coverageInset_subset _ hzv
      rw [hqb] at hzt
      exact Or.inl hzt
  calc ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * (E.card : ENNReal)
      = ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * (V.card : ENNReal) := by
        rw [hVcard]
    _ = rgTorusArea T (rgTorusVertexInsetUnion T V) := (rgTorusArea_vertexInsetUnion T V).symm
    _ ≤ _ := rgTorusArea_mono T hsub

end

end TiltedIsing.Impl.RG

end
