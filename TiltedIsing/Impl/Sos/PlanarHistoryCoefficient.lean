-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryEnlargement
public import TiltedIsing.Impl.Lozenge.GeometryContainment
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Literal enlarged sums on the intrinsic finite planar carrier

§3.2.5 [`sec:sos-mixed-coefficients`]. Each unordered physical history occurs once.
The reference is explicit; no window or
periodic realization is a summation index.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The planar reference has the sorting carrier's three retained orders. -/
theorem planarHistory_reference_orders (φ : PlanarFootprintReference) :
    IsMonotoneSurface φ.spin := by
  have hi (i : Fin 3) : AntitoneIn i φ.spin := by
    intro c
    apply planarHistory_antitone φ.spin φ.monotone
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  exact ⟨hi 0, hi 1, hi 2⟩

/-- Physical oriented reference faces project without multiplicity. -/
theorem planarHistory_faceTile_injective (φ : PlanarFootprintReference) :
    Set.InjOn SosFinitePlanarHistory.faceTile (orientedReferenceFaces φ.spin) := by
  intro q hq r hr he
  have hq' := orientedReferenceFace_positive_of_monotone φ.spin
    (planarHistory_reference_orders φ) q hq
  have hr' := orientedReferenceFace_positive_of_monotone φ.spin
    (planarHistory_reference_orders φ) r hr
  have hinj := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1
  have he' : surfacePlaquetteEdge φ.spin ⟨q.1, hq'.2⟩ =
      surfacePlaquetteEdge φ.spin ⟨r.1, hr'.2⟩ := he
  exact Prod.ext (congrArg Subtype.val (hinj he')) (hq'.1.trans hr'.1.symm)

/-- A finite lozenge pattern has finitely many physical reference faces. -/
theorem planarHistory_patternFaces_finite (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) :
    {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ P}.Finite := by
  apply Set.Finite.of_finite_image
    (P.finite_toSet.subset (Set.image_subset_iff.mpr (fun _ hq => hq.2)))
  exact (planarHistory_faceTile_injective φ).mono (fun _ hq => hq.1)

/-- Any projected plaquette belongs to the tube centered at itself, with
positive area supplied by its black triangle. No row hypothesis is needed. -/
theorem planarHistory_tile_in_tube (φ : Set (HexVertex × HexVertex))
    (A : Set (HexVertex × HexVertex)) (b : Bond) (hb : plaquetteEdge b.1 b.2 ∈ A)
    (hφ : plaquetteEdge b.1 b.2 ∈ φ) {R : ℝ} (hR : 2 ≤ R) :
    plaquetteEdge b.1 b.2 ∈ tilingClosure φ
      (triangularBallUnion (lozengeCenter '' A) R) := by
  obtain ⟨p, i, he⟩ : ∃ p i, plaquetteEdge b.1 b.2 =
      (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) := by
    rcases b with ⟨c, j⟩
    fin_cases j
    · exact ⟨diagProj c, 0, rfl⟩
    · refine ⟨diagProj c - (1, 0), 1, ?_⟩
      simp [plaquetteEdge, honeycombNeighborCoord, Prod.sub_def, Prod.add_def]
    · exact ⟨diagProj c - (1, 1), 2, rfl⟩
  refine ⟨hφ, ?_⟩
  have hsub : triangleRegion (blackVertex p) ⊆
      lozengeRegion (plaquetteEdge b.1 b.2) ∩
        triangularBallUnion (lozengeCenter '' A) R := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [he]
      exact Or.inl hx
    · change ∃ z ∈ lozengeCenter '' A, x ∈ triangularBall z R
      refine ⟨_, ⟨_, hb, rfl⟩, ?_⟩
      rw [he]
      exact blackTriangle_subset_centerBall p i hR hx
  exact (diagonalArea_blackTriangle_pos p).trans_le (by unfold diagonalArea; gcongr)

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- The entire base component footprint survives the deterministic enlargement. -/
theorem componentTiles_subset_selectedPattern (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (C : h.overlapGraph.ConnectedComponent) :
    (h.componentTiles C : Set _) ⊆ h.selectedPattern β C := by
  intro e he
  unfold selectedPattern
  split_ifs
  · exact he
  · by_cases hret : e ∈ h.retainedSliceTiles C (historyLength β)
    · obtain ⟨d, hret⟩ := Set.mem_iUnion.mp hret
      obtain ⟨p, hdp, he⟩ := Set.mem_iUnion₂.mp hret
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      have hq' := (h.sliceFaces_finite d p.1 p.2).mem_toFinset.mp hq
      have hqφ : q ∈ orientedReferenceFaces φ.spin := by
        have hf := hq'.1
        cases d with
        | inl a => exact hf.1
        | inr g => exact hf.2
      have hpos := orientedReferenceFace_positive_of_monotone φ.spin
        (planarHistory_reference_orders φ) q hqφ
      apply Or.inl
      apply Set.mem_iUnion.mpr
      refine ⟨d, Set.mem_iUnion₂.mpr ⟨p, hdp, ?_⟩⟩
      exact planarHistory_tile_in_tube (surfacePlaquetteImage φ.spin)
        (h.sliceTiles d p : Set _) q.1
        (Finset.mem_image.mpr ⟨q, hq, rfl⟩) ⟨⟨q.1, hpos.2⟩, rfl⟩ hR
    · exact Or.inr ⟨he, hret⟩

/-- Exact enlarged union implies containment of every carried physical
footprint in the reference faces of that union. -/
theorem assignedFootprint_subset_of_summandIncluded (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hi : h.summandIncluded β P) (d : h.Defect) :
    h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.spin | faceTile q ∈ P} := by
  intro q hq
  refine ⟨h.assignedFootprint_subset d hq, ?_⟩
  have hc : q ∈ h.componentFootprint (h.overlapGraph.connectedComponentMk d) :=
    Set.mem_iUnion₂.mpr ⟨d, by simp, hq⟩
  have ht : faceTile q ∈ h.selectedPattern β (h.overlapGraph.connectedComponentMk d) :=
    h.componentTiles_subset_selectedPattern β hR _
      (Finset.mem_image.mpr ⟨q,
        (h.componentFootprint_finite _).mem_toFinset.mpr hc, rfl⟩)
  have hm := Set.mem_iUnion.mpr ⟨h.overlapGraph.connectedComponentMk d, ht⟩
  rwa [hi.2.2] at hm

/-- Exhaustive confinement for *all* summands of the literal planar
coefficient, before the history is quantified (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
theorem summand_confinement (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    ∃ W : Finset Cube, ∀ h : SosFinitePlanarHistory φ,
      h.summandIncluded β P → h.modificationWindow ⊆ W := by
  obtain ⟨W, hW⟩ := confinement φ
    {q ∈ orientedReferenceFaces φ.spin | faceTile q ∈ P}
    (planarHistory_patternFaces_finite φ P)
  exact ⟨W, fun h hi => hW h (h.assignedFootprint_subset_of_summandIncluded β hR P hi)⟩

end SosFinitePlanarHistory

/-- Literal enlarged planar history sum at a specified reference
(§3.2.5 [`sec:sos-mixed-coefficients`]). Reference independence is a separate theorem. -/
def sosPlanarEnlargedCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosFinitePlanarHistory φ,
    if h.summandIncluded β P then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- Thin part of the same literal sum, using the source high-excess mass test. -/
def sosPlanarEnlargedThinCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosFinitePlanarHistory φ,
    if h.summandIncluded β P ∧ h.summandThin β P then
      ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- Fat part is exactly the complementary summand test. -/
def sosPlanarEnlargedFatCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosFinitePlanarHistory φ,
    if h.summandIncluded β P ∧ ¬ h.summandThin β P then
      ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- The thin and fat parts partition the same nonnegative history sum. -/
theorem sosPlanarEnlargedCoefficientAt_eq_thin_add_fat (φ : PlanarFootprintReference)
    (β : ℝ) (P : Finset (HexVertex × HexVertex)) :
    sosPlanarEnlargedCoefficientAt φ β P = sosPlanarEnlargedThinCoefficientAt φ β P +
      sosPlanarEnlargedFatCoefficientAt φ β P := by
  unfold sosPlanarEnlargedCoefficientAt sosPlanarEnlargedThinCoefficientAt
    sosPlanarEnlargedFatCoefficientAt
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro h
  by_cases hi : h.summandIncluded β P <;>
    by_cases ht : h.summandThin β P <;> simp [hi, ht]

end
end TiltedIsing.Impl.Sos
end

/-!
## Literal reference-indexed history sums 

```lean
theorem summand_confinement (φ : PlanarFootprintReference) (β : ℝ)
 (hR: 2 ≤ historyRadius β) (P: Finset (HexVertex × HexVertex)):
 ∃ W: Finset Cube, ∀ h: SosFinitePlanarHistory φ,
 h.summandIncluded β P → h.modificationWindow ⊆ W
```

```lean
def sosPlanarEnlargedCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)): ENNReal :=
 ∑' h: SosFinitePlanarHistory φ,
 if h.summandIncluded β P then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0
```

```lean
def sosPlanarEnlargedThinCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)): ENNReal :=
 ∑' h: SosFinitePlanarHistory φ,
 if h.summandIncluded β P ∧ h.summandThin β P then
 ENNReal.ofReal (Real.exp (-β * h.excess)) else 0
```

```lean
def sosPlanarEnlargedFatCoefficientAt (φ : PlanarFootprintReference) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)): ENNReal :=
 ∑' h: SosFinitePlanarHistory φ,
 if h.summandIncluded β P ∧ ¬ h.summandThin β P then
 ENNReal.ofReal (Real.exp (-β * h.excess)) else 0
```

```lean
theorem sosPlanarEnlargedCoefficientAt_eq_thin_add_fat (φ : PlanarFootprintReference)
 (β : ℝ) (P: Finset (HexVertex × HexVertex)):
 sosPlanarEnlargedCoefficientAt φ β P = sosPlanarEnlargedThinCoefficientAt φ β P +
 sosPlanarEnlargedFatCoefficientAt φ β P
```

* Reference: `φ` is explicit. These are the literal planar sums at a
 reference; they are not the canonical
 bulk coefficient independent of every auxiliary choice.
* Pattern: every finite lozenge set `P`, with the actual exact-union and
 enlarged-connectedness test from §3.2.5 [`sec:sos-mixed-coefficients`]; there is no replacement
 value for invalid patterns apart from the empty physical-history sum.
* Histories: every intrinsic finite two-step history, each unordered family
 counted once; no window, cutoff, or realization label is summed over.
* Weight: `exp (-β * h.excess)` uses the two physical bond excesses against
 their actual stage references, as opposed to a transported scalar.
* Parts: the source thin test and its literal complement. The partition
 theorem uses nonnegative series and needs no summability hypothesis.
* Exhaustiveness: for `historyRadius β ≥ 2`, `summand_confinement` chooses
 a common window before every included history. Positive-area tube
 containment proves every base footprint lies in its selected pattern;
 injectivity of reference-face projection makes the inverse image of `P`
 finite. Thus the earlier footprint confinement applies to every summand.
* No periodic comparison, reference-independence, finiteness estimate or
 Proposition 4.15 [`prop:interface-perturbed-positive-completion`] node is claimed by these declarations.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistory_reference_orders`

```lean
theorem planarHistory_reference_orders (φ : PlanarFootprintReference) :
    IsMonotoneSurface φ.spin
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_faceTile_injective`

```lean
theorem planarHistory_faceTile_injective (φ : PlanarFootprintReference) :
    Set.InjOn SosFinitePlanarHistory.faceTile (orientedReferenceFaces φ.spin)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_patternFaces_finite`

```lean
theorem planarHistory_patternFaces_finite (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) :
    {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ P}.Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_tile_in_tube`

```lean
theorem planarHistory_tile_in_tube (φ : Set (HexVertex × HexVertex))
    (A : Set (HexVertex × HexVertex)) (b : Bond) (hb : plaquetteEdge b.1 b.2 ∈ A)
    (hφ : plaquetteEdge b.1 b.2 ∈ φ) {R : ℝ} (hR : 2 ≤ R) :
    plaquetteEdge b.1 b.2 ∈ tilingClosure φ
      (triangularBallUnion (lozengeCenter '' A) R)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentTiles_subset_selectedPattern`

```lean
theorem componentTiles_subset_selectedPattern (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (C : h.overlapGraph.ConnectedComponent) :
    (h.componentTiles C : Set _) ⊆ h.selectedPattern β C
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `assignedFootprint_subset_of_summandIncluded`

```lean
theorem assignedFootprint_subset_of_summandIncluded (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hi : h.summandIncluded β P) (d : h.Defect) :
    h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.spin | faceTile q ∈ P}
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
