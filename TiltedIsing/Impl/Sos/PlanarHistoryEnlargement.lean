-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryConfinement
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.Lozenge.GeometryPaths

/-! # Intrinsic finite planar enlargement tests

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; §3.2.5 [`sec:sos-mixed-coefficients`]. These are tests on actual
finite planar histories, with no window or realization among the indices.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- The actual outer defects, without an ordering. -/
abbrev OuterDefect (h : SosFinitePlanarHistory φ) := ↥h.outerDefects

/-- The actual inner defects, over their intermediate reference. -/
abbrev InnerDefect (h : SosFinitePlanarHistory φ) := ↥h.innerDefects

/-- All actual assigned physical faces, with direction labels retained. -/
def footprint (h : SosFinitePlanarHistory φ) : Set OrientedReferenceFace :=
  ⋃ d, h.assignedFootprint d

theorem faceCarrier_subset (h : SosFinitePlanarHistory φ) (q : OrientedReferenceFace) :
    h.faceCarrier q ⊆ orientedReferenceFaces φ.spin := by
  rintro r (hr | ⟨d, _, _, hr⟩)
  · exact hr.1 ▸ hr.2.2
  · exact hr.1

theorem assignedFootprint_subset (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    h.assignedFootprint d ⊆ orientedReferenceFaces φ.spin := by
  cases d with
  | inl a => exact fun _ hr => hr.1
  | inr a =>
    intro r hr
    obtain ⟨q, _, hr⟩ := Set.mem_iUnion₂.mp hr
    exact h.faceCarrier_subset q hr

theorem footprint_subset (h : SosFinitePlanarHistory φ) :
    h.footprint ⊆ orientedReferenceFaces φ.spin := by
  intro r hr
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hr
  exact h.assignedFootprint_subset d hd

/-- No oriented reference face belongs to two different plane components. -/
theorem componentFootprint_disjoint (h : SosFinitePlanarHistory φ)
    (C D : h.overlapGraph.ConnectedComponent) (hne : C ≠ D) :
    Disjoint (h.componentFootprint C) (h.componentFootprint D) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hr
  obtain ⟨b, hb, hrb⟩ := Set.mem_iUnion₂.mp hs
  have heq : a ≠ b := by
    intro hab
    subst b
    exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff D a).mp hb))
  have hadj : h.overlapGraph.Adj a b := ⟨heq, r, hra, hrb⟩
  have hbC := C.mem_supp_of_adj_mem_supp ha hadj
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mp hbC).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff D b).mp hb))

/-- Every assigned face lies in its unique component; no component index
is an extra multiplicity in the planar coefficient (Definition 3.14 [`def:history-footprint`]). -/
theorem footprint_eq_components (h : SosFinitePlanarHistory φ) :
    h.footprint = ⋃ C, h.componentFootprint C := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨h.overlapGraph.connectedComponentMk d,
      Set.mem_iUnion₂.mpr ⟨d, by simp, hd⟩⟩
  · intro hr
    obtain ⟨C, hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion.mpr ⟨d, hd⟩

/-- The planar stack cover consists exactly of the outer footprints and
the common-reference portions of the inner footprints in the component.
Every creating owner's footprint belongs to that same component; this
derives the carrier-union reduction rather than assuming an owner choice
(the proof of Lemma 3.20 [`lem:sos-stack-cover`], used in the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem componentFootprint_eq_outer_union_common (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      (⋃ a : h.OuterDefect, ⋃ (_ : Sum.inl a ∈ C.supp), h.outerFootprint a) ∪
      (⋃ g : h.InnerDefect, ⋃ (_ : Sum.inr g ∈ C.supp),
        h.innerFootprint g ∩ orientedReferenceFaces φ.spin) := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd, hrd⟩ := Set.mem_iUnion₂.mp hr
    cases d with
    | inl a => exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hd, hrd⟩)
    | inr g =>
      obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hrd
      rcases hqr with hcommon | ⟨a, ha, hnew, hra⟩
      · rcases hcommon with ⟨rfl, _, hrφ⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, hd, hq, hrφ⟩)
      · let a' : h.OuterDefect := ⟨a, ha⟩
        have hrg : r ∈ h.carriedFootprint g :=
          Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨a, ha, hnew, hra⟩⟩
        have hadj : h.overlapGraph.Adj (Sum.inr g) (Sum.inl a') :=
          ⟨by simp, r, hrg, hra⟩
        exact Or.inl (Set.mem_iUnion₂.mpr
          ⟨a', C.mem_supp_of_adj_mem_supp hd hadj, hra⟩)
  · rintro (hr | hr)
    · obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hr
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hra⟩
    · obtain ⟨g, hg, hrg⟩ := Set.mem_iUnion₂.mp hr
      refine Set.mem_iUnion₂.mpr ⟨Sum.inr g, hg, ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hrg.1, Or.inl ⟨rfl, hrg.1.1, hrg.2⟩⟩

/-- The direction of an actual planar defect (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
def defectAxis (h : SosFinitePlanarHistory φ) : h.Defect → Fin 3 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The outer footprint or common-reference inner footprint used by the
stack cover, before cutting it into normal-and-slot slices. -/
def coverFaces (h : SosFinitePlanarHistory φ) : h.Defect → Set OrientedReferenceFace :=
  Sum.elim h.outerFootprint (fun g => h.innerFootprint g ∩ orientedReferenceFaces φ.spin)

theorem coverFaces_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) : (h.coverFaces d).Finite := by
  cases d with
  | inl a => exact h.outerFootprint_finite a
  | inr g => exact (h.innerFootprint_finite g).inter_of_left _

/-- One source incidence slice, retaining the actual square of the plane
and the face normal rather than identifying their period orbits. -/
def sliceFaces (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (v : Square) (j : Fin 3) : Set OrientedReferenceFace :=
  {q ∈ h.coverFaces d | q.1.2 = j ∧ axisPlanePoint (h.defectAxis d) q.1.1 = v}

theorem sliceFaces_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (v : Square) (j : Fin 3) : (h.sliceFaces d v j).Finite :=
  (h.coverFaces_finite d).subset (fun _ hq => hq.1)

/-- All slot-and-normal slices recover precisely the unsliced physical
footprint, with no injectivity or diameter premise. -/
theorem coverFaces_eq_slices (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    h.coverFaces d = ⋃ v, ⋃ j, h.sliceFaces d v j := by
  ext q
  constructor
  · intro hq
    exact Set.mem_iUnion₂.mpr ⟨axisPlanePoint (h.defectAxis d) q.1.1, q.1.2,
      hq, rfl, rfl⟩
  · intro hq
    obtain ⟨_, _, hq⟩ := Set.mem_iUnion₂.mp hq
    exact hq.1

/-- The actual finite set of nonempty planar incidence slots for a defect.
This carrier counts a geometric slot once even if it contains many faces. -/
def sliceSlots (h : SosFinitePlanarHistory φ) (d : h.Defect) : Set (Square × Fin 3) :=
  (fun q : OrientedReferenceFace => (axisPlanePoint (h.defectAxis d) q.1.1, q.1.2)) ''
    h.coverFaces d

theorem sliceSlots_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) : (h.sliceSlots d).Finite := (h.coverFaces_finite d).image _

theorem mem_sliceSlots_iff (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (v : Square) (j : Fin 3) :
    (v, j) ∈ h.sliceSlots d ↔ (h.sliceFaces d v j).Nonempty := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨q, hq, congrArg Prod.snd he, congrArg Prod.fst he⟩
  · rintro ⟨q, hq, hj, hv⟩
    exact ⟨q, hq, Prod.ext hv hj⟩

/-- The full plane stack-cover union equals the actual carried footprint
of the component. The proof uses the creating-owner reduction, so it
also covers faces produced by more than one outer candidate. -/
theorem componentFootprint_eq_slices (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ v, ⋃ j, h.sliceFaces d v j := by
  rw [← show (⋃ d ∈ C.supp, h.coverFaces d) =
    (⋃ d ∈ C.supp, ⋃ v, ⋃ j, h.sliceFaces d v j) by
      simp only [← coverFaces_eq_slices]]
  rw [h.componentFootprint_eq_outer_union_common]
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hqa⟩
    · obtain ⟨g, hg, hqg⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr g, hg, hqg⟩
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    cases d with
    | inl a => exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hd, hqd⟩)
    | inr g => exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, hd, hqd⟩)

/-- Empty slots can be removed from the plane stack cover without changing
any covered face. This is the finite index used for the planar coefficient. -/
theorem componentFootprint_eq_nonemptySlices (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ p ∈ h.sliceSlots d, h.sliceFaces d p.1 p.2 := by
  rw [h.componentFootprint_eq_slices]
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨v, j, hq⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨d, hd, Set.mem_iUnion₂.mpr
      ⟨(v,j), (h.mem_sliceSlots_iff d v j).mpr ⟨q, hq⟩, hq⟩⟩
  · intro hq
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨p, _, hq⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨d, hd, Set.mem_iUnion₂.mpr ⟨p.1, p.2, hq⟩⟩

/-- Project an oriented reference face onto its actual planar lozenge. -/
def faceTile (q : OrientedReferenceFace) : HexVertex × HexVertex :=
  plaquetteEdge q.1.1 q.1.2

/-- The finite planar lozenge footprint of a base history component. -/
def componentTiles (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : Finset (HexVertex × HexVertex) :=
  (h.componentFootprint_finite C).toFinset.image faceTile

/-- The actual planar lozenges of one normal-and-slot slice. -/
def sliceTiles (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (p : Square × Fin 3) : Finset (HexVertex × HexVertex) :=
  (h.sliceFaces_finite d p.1 p.2).toFinset.image faceTile

/-- Planar long incidence slices. At the source regime `L > 1`, dots
are excluded by their cardinality and retained wall slices are precisely
the long rows (the proof of Proposition 3.6 [`prop:stack-witness`]; §3.2.5 [`sec:sos-mixed-coefficients`]). -/
def retainedSlice (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ)
    (d : h.Defect) (p : Square × Fin 3) : Prop :=
  d ∈ C.supp ∧ p ∈ h.sliceSlots d ∧ L ≤ ((h.sliceTiles d p).card : ℝ)

/-- The tiles covered by retained planar slices. Repeated slice
representations have no effect on this union. -/
def retainedSliceTiles (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) : Set (HexVertex × HexVertex) :=
  ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), (h.sliceTiles d p : Set _)

/-- The actual planar tube around one incidence slice, computed by
positive-area tiling closure of its union of open radius-`R` balls. -/
def sliceTube (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) (R : ℝ) : Set (HexVertex × HexVertex) :=
  tilingClosure (surfacePlaquetteImage φ.spin)
    (triangularBallUnion (lozengeCenter '' (h.sliceTiles d p : Set _)) R)

/-- The planar deterministic enlargement: all retained tubes and exactly
the uncovered remainder of the component footprint (the proof of Proposition 3.6 [`prop:stack-witness`]). -/
def sliceEnlargement (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) : Set (HexVertex × HexVertex) :=
  (⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R) ∪
    ((h.componentTiles C : Set _) \ h.retainedSliceTiles C L)

/-- The planar source high/low choice of `Q(C)` (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
def selectedPattern (h : SosFinitePlanarHistory φ) (β : ℝ)
    (C : h.overlapGraph.ConnectedComponent) : Set (HexVertex × HexVertex) :=
  if ((h.componentTiles C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C then
    (h.componentTiles C : Set _)
  else h.sliceEnlargement C (historyLength β) (historyRadius β)

/-- Join base components whose actual selected planar patterns overlap. -/
def enlargedGraph (h : SosFinitePlanarHistory φ) (β : ℝ) :
    SimpleGraph h.overlapGraph.ConnectedComponent where
  Adj C D := C ≠ D ∧ (h.selectedPattern β C ∩ h.selectedPattern β D).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Exact connected-union test for a planar coefficient summand. -/
def summandIncluded (h : SosFinitePlanarHistory φ) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : Prop :=
  Nonempty h.overlapGraph.ConnectedComponent ∧ (h.enlargedGraph β).Connected ∧
    (⋃ C, h.selectedPattern β C) = (P : Set _)

/-- The high-excess footprint mass used for the planar thin/fat split. -/
def highExcessMass (h : SosFinitePlanarHistory φ) (β : ℝ) : ℝ :=
  ∑ C : h.overlapGraph.ConnectedComponent,
    if ((h.componentTiles C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C then
      (h.componentTiles C).card else 0

/-- The planar summand's source thin test (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def summandThin (h : SosFinitePlanarHistory φ) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : Prop :=
  historyThinThreshold β * P.card ≤ h.highExcessMass β

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Intrinsic planar enlargement tests 

```lean
def selectedPattern (h: SosFinitePlanarHistory φ) (β : ℝ)
 (C: h.overlapGraph.ConnectedComponent): Set (HexVertex × HexVertex) :=
 if ((h.componentTiles C).card: ℝ) / Real.sqrt β ≤ h.componentExcess C then
 (h.componentTiles C: Set _)
 else h.sliceEnlargement C (historyLength β) (historyRadius β)
```

```lean
def enlargedGraph (h: SosFinitePlanarHistory φ) (β : ℝ):
 SimpleGraph h.overlapGraph.ConnectedComponent where
 Adj C D := C ≠ D ∧ (h.selectedPattern β C ∩ h.selectedPattern β D).Nonempty
 symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
 loopless := ⟨fun _ h => h.1 rfl⟩
```

```lean
def summandIncluded (h: SosFinitePlanarHistory φ) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)): Prop :=
 Nonempty h.overlapGraph.ConnectedComponent ∧ (h.enlargedGraph β).Connected ∧
 (⋃ C, h.selectedPattern β C) = (P: Set _)
```

```lean
def highExcessMass (h: SosFinitePlanarHistory φ) (β : ℝ): ℝ :=
 ∑ C: h.overlapGraph.ConnectedComponent,
 if ((h.componentTiles C).card: ℝ) / Real.sqrt β ≤ h.componentExcess C then
 (h.componentTiles C).card else 0
```

```lean
def summandThin (h: SosFinitePlanarHistory φ) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)): Prop :=
 historyThinThreshold β * P.card ≤ h.highExcessMass β
```

* Carrier: `h: SosFinitePlanarHistory φ`; there is no chosen window,
 torus, or realization in a test or counting index.
* Base components: actual carried-footprint `overlapGraph` components;
 `componentFootprint_eq_nonemptySlices` proves that complete physical
 normal-and-slot slices recover their footprints, including every owner.
* High/low excess (§3.2.5 [`sec:sos-mixed-coefficients`]): `selectedPattern` compares the isolated
 component excess with `|P_C| / √β`, the manuscript's `B = √β`.
* Low branch: `sliceEnlargement` is the tiling closure of the retained
 radius-`historyRadius β` ball unions plus exactly the uncovered footprint.
 Retained slices have threshold `historyLength β` and keep actual slots.
* Enlarged component (§3.2.5 [`sec:sos-mixed-coefficients`]): `enlargedGraph` joins precisely the
 overlapping selected patterns. `summandIncluded` requires a nonempty
 base-component carrier, connected enlarged graph, and union exactly `P`.
* Thin/fat split (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `highExcessMass` sums the high-excess
 component footprint sizes; `summandThin` applies the source threshold.
 The fat test is its complement on included histories.
* These reference-indexed definitions do not claim independence of the
 reference or identify these planar slices with periodic interval rows.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `OuterDefect`

```lean
abbrev OuterDefect (h : SosFinitePlanarHistory φ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `InnerDefect`

```lean
abbrev InnerDefect (h : SosFinitePlanarHistory φ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `footprint`

```lean
def footprint (h : SosFinitePlanarHistory φ) : Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `faceCarrier_subset`

```lean
theorem faceCarrier_subset (h : SosFinitePlanarHistory φ) (q : OrientedReferenceFace) :
    h.faceCarrier q ⊆ orientedReferenceFaces φ.spin
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `assignedFootprint_subset`

```lean
theorem assignedFootprint_subset (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    h.assignedFootprint d ⊆ orientedReferenceFaces φ.spin
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `footprint_subset`

```lean
theorem footprint_subset (h : SosFinitePlanarHistory φ) :
    h.footprint ⊆ orientedReferenceFaces φ.spin
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentFootprint_disjoint`

```lean
theorem componentFootprint_disjoint (h : SosFinitePlanarHistory φ)
    (C D : h.overlapGraph.ConnectedComponent) (hne : C ≠ D) :
    Disjoint (h.componentFootprint C) (h.componentFootprint D)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `footprint_eq_components`

```lean
theorem footprint_eq_components (h : SosFinitePlanarHistory φ) :
    h.footprint = ⋃ C, h.componentFootprint C
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentFootprint_eq_outer_union_common`

```lean
theorem componentFootprint_eq_outer_union_common (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      (⋃ a : h.OuterDefect, ⋃ (_ : Sum.inl a ∈ C.supp), h.outerFootprint a) ∪
      (⋃ g : h.InnerDefect, ⋃ (_ : Sum.inr g ∈ C.supp),
        h.innerFootprint g ∩ orientedReferenceFaces φ.spin)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `defectAxis`

```lean
def defectAxis (h : SosFinitePlanarHistory φ) : h.Defect → Fin 3
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `coverFaces`

```lean
def coverFaces (h : SosFinitePlanarHistory φ) : h.Defect → Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `coverFaces_finite`

```lean
theorem coverFaces_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) : (h.coverFaces d).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceFaces`

```lean
def sliceFaces (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (v : Square) (j : Fin 3) : Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceFaces_finite`

```lean
theorem sliceFaces_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (v : Square) (j : Fin 3) : (h.sliceFaces d v j).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `coverFaces_eq_slices`

```lean
theorem coverFaces_eq_slices (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    h.coverFaces d = ⋃ v, ⋃ j, h.sliceFaces d v j
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceSlots`

```lean
def sliceSlots (h : SosFinitePlanarHistory φ) (d : h.Defect) : Set (Square × Fin 3)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceSlots_finite`

```lean
theorem sliceSlots_finite (h : SosFinitePlanarHistory φ)
    (d : h.Defect) : (h.sliceSlots d).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `mem_sliceSlots_iff`

```lean
theorem mem_sliceSlots_iff (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (v : Square) (j : Fin 3) :
    (v, j) ∈ h.sliceSlots d ↔ (h.sliceFaces d v j).Nonempty
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentFootprint_eq_slices`

```lean
theorem componentFootprint_eq_slices (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ v, ⋃ j, h.sliceFaces d v j
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentFootprint_eq_nonemptySlices`

```lean
theorem componentFootprint_eq_nonemptySlices (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ p ∈ h.sliceSlots d, h.sliceFaces d p.1 p.2
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `faceTile`

```lean
def faceTile (q : OrientedReferenceFace) : HexVertex × HexVertex
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentTiles`

```lean
def componentTiles (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : Finset (HexVertex × HexVertex)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceTiles`

```lean
def sliceTiles (h : SosFinitePlanarHistory φ) (d : h.Defect)
    (p : Square × Fin 3) : Finset (HexVertex × HexVertex)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `retainedSlice`

```lean
def retainedSlice (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ)
    (d : h.Defect) (p : Square × Fin 3) : Prop
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `retainedSliceTiles`

```lean
def retainedSliceTiles (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) : Set (HexVertex × HexVertex)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceTube`

```lean
def sliceTube (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) (R : ℝ) : Set (HexVertex × HexVertex)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `sliceEnlargement`

```lean
def sliceEnlargement (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) : Set (HexVertex × HexVertex)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
