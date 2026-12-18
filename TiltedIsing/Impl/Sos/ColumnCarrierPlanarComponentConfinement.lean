-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPatternFaces
public import TiltedIsing.Impl.Sos.PlanarHistoryComponentDeletionEnlargement
public import TiltedIsing.Impl.Sos.PlanarHistoryActualRealization
public import TiltedIsing.Impl.Sos.PlanarHistorySelectedBounds

/-! # Confinement for a component of an arbitrary planar history

The retained history is a summand of its enlarged component pattern. The
existing single-summand confinement theorem then applies to that history;
the A-level deletion equality transfers the box and column estimates back
to the original history (§6.4 [`sec:sos-physical-limit`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- A bound on the diagonal distance of a triangle centroid bounds both
integer coordinates of its lattice anchor. -/
theorem triangleCenter_anchorCoordinates_bounded (v : HexVertex) {R : ℝ}
    (hR : 0 ≤ R)
    (hcenter : periodDistance true (triangleCenter v) 0 ≤ R) :
    |(v.1.1 : ℝ)| ≤ 2 * (R + 1) + 1 ∧
    |(v.1.2 : ℝ)| ≤ 2 * (R + 1) + 1 := by
  have hdist := planarHistory_periodDistance_eq_dist (triangleCenter v) 0
  rw [hdist] at hcenter
  have hsq : triangularDistanceSq (triangleCenter v) 0 ≤ R ^ 2 := by
    rw [← diagonalEuclidean_dist_sq]
    nlinarith [dist_nonneg (x := diagonalEuclidean (triangleCenter v))
      (y := diagonalEuclidean (0 : DiagonalPoint))]
  have hball : triangleCenter v ∈ triangularBall 0 (R + 1) := by
    constructor
    · linarith
    · change triangularDistanceSq (triangleCenter v) 0 < (R + 1) ^ 2
      nlinarith
  obtain ⟨hx, hy⟩ := triangularBall_coordinate_bounds hball
  have hxShift : |(v.1.1 : ℝ) - (triangleCenter v).1| ≤ 1 := by
    simp [triangleCenter, latticePoint]
    split_ifs <;> norm_num
  have hyShift : |(v.1.2 : ℝ) - (triangleCenter v).2| ≤ 1 := by
    simp [triangleCenter, latticePoint]
    split_ifs <;> norm_num
  constructor
  · calc
      |(v.1.1 : ℝ)| = |(triangleCenter v).1 +
          ((v.1.1 : ℝ) - (triangleCenter v).1)| := by congr 1 <;> ring
      _ ≤ |(triangleCenter v).1| +
          |(v.1.1 : ℝ) - (triangleCenter v).1| := abs_add_le _ _
      _ ≤ 2 * (R + 1) + 1 := by
        have : |(triangleCenter v).1| < 2 * (R + 1) := by simpa using hx
        linarith [abs_nonneg ((triangleCenter v).1)]
  · calc
      |(v.1.2 : ℝ)| = |(triangleCenter v).2 +
          ((v.1.2 : ℝ) - (triangleCenter v).2)| := by congr 1 <;> ring
      _ ≤ |(triangleCenter v).2| +
          |(v.1.2 : ℝ) - (triangleCenter v).2| := abs_add_le _ _
      _ ≤ 2 * (R + 1) + 1 := by
        have : |(triangleCenter v).2| < 2 * (R + 1) := by simpa using hy
        linarith [abs_nonneg ((triangleCenter v).2)]

/-- A bounded set of diagonal-lattice tiles is finite. This is the
discreteness step behind the finite enlarged component carrier. -/
theorem finite_tiles_of_centroidBounds (R : ℝ) (hR : 0 ≤ R)
    (S : Set (HexVertex × HexVertex))
    (hS : ∀ e ∈ S,
      periodDistance true (triangleCenter e.1) 0 ≤ R ∧
      periodDistance true (triangleCenter e.2) 0 ≤ R) : S.Finite := by
  classical
  let N : ℕ := ⌈2 * (R + 1) + 1⌉₊
  let I : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  let V : Set HexVertex := (I ×ˢ I) ×ˢ (Set.univ : Set Bool)
  let T : Set (HexVertex × HexVertex) := V ×ˢ V
  have hI : I.Finite := Set.finite_Icc _ _
  have hII : (I ×ˢ I).Finite := hI.prod hI
  have hV : V.Finite := hII.prod Set.finite_univ
  have hT : T.Finite := hV.prod hV
  apply hT.subset
  intro e he
  change e.1 ∈ V ∧ e.2 ∈ V
  rcases hS e he with ⟨he₁, he₂⟩
  have hcoord₁ := triangleCenter_anchorCoordinates_bounded e.1 hR he₁
  have hcoord₂ := triangleCenter_anchorCoordinates_bounded e.2 hR he₂
  have hN : 2 * (R + 1) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_ceil (2 * (R + 1) + 1))
  have hInt (z : ℤ) (hz : |(z : ℝ)| ≤ 2 * (R + 1) + 1) :
      z ∈ I := by
    have hz' : |z| ≤ (N : ℤ) := by
      exact_mod_cast (le_trans hz hN)
    exact abs_le.mp hz'
  constructor
  · change ((e.1.1.1 ∈ I ∧ e.1.1.2 ∈ I) ∧ e.1.2 ∈ (Set.univ : Set Bool))
    exact ⟨⟨hInt e.1.1.1 hcoord₁.1, hInt e.1.1.2 hcoord₁.2⟩, Set.mem_univ _⟩
  · change ((e.2.1.1 ∈ I ∧ e.2.1.2 ∈ I) ∧ e.2.2 ∈ (Set.univ : Set Bool))
    exact ⟨⟨hInt e.2.1.1 hcoord₂.1, hInt e.2.1.2 hcoord₂.2⟩, Set.mem_univ _⟩

/-- The selected enlargement of one finite planar history component is a
finite set of tiles. Its footprint tiles are finite, and every added tube
lies in a bounded lattice-coordinate box. -/
theorem selectedPattern_finite (h : SosFinitePlanarHistory φ) (β : ℝ)
    (C : h.overlapGraph.ConnectedComponent) :
    (h.selectedPattern β C).Finite := by
  obtain ⟨r, hr, htiles⟩ := planarHistory_finite_centroid_bound (h.componentTiles C)
  have hβ : 0 ≤ historyRadius β := by
    unfold historyRadius
    exact_mod_cast (Nat.zero_le (⌈β ^ (1 / 100 : ℝ)⌉₊))
  have hb : ∀ a ∈ h.componentTiles C,
      periodDistance true (triangleCenter a.1) 0 ≤ r ∧
      periodDistance true (triangleCenter a.2) 0 ≤ r := htiles
  let R := r + historyRadius β + 10
  have hcenters : ∀ e ∈ h.selectedPattern β C,
      periodDistance true (triangleCenter e.1) 0 ≤ R ∧
      periodDistance true (triangleCenter e.2) 0 ≤ R := by
    intro e he
    obtain ⟨_, h₁, h₂⟩ := h.selectedPattern_centroid_bounds β hβ 0 r C hb e he
    exact ⟨by simpa [R] using h₁, by simpa [R] using h₂⟩
  exact finite_tiles_of_centroidBounds R (by dsimp [R]; linarith)
    (h.selectedPattern β C) hcenters

/-- The finite tile carrier of an enlarged component is the union of the
finite selected patterns of its base components.  This is the source
component pattern `P_A` (§6.4 [`sec:sos-physical-limit`]). -/
noncomputable def planarEnlargedComponentTiles (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) :
    Finset (HexVertex × HexVertex) := by
  classical
  letI : Fintype h.Defect := Fintype.ofFinite _
  letI : Fintype h.overlapGraph.ConnectedComponent := Fintype.ofFinite _
  let Cset : Finset h.overlapGraph.ConnectedComponent :=
    (Finset.univ : Finset h.overlapGraph.ConnectedComponent).filter
      (fun C => C ∈ A.supp)
  exact Finset.biUnion Cset (fun C => (h.selectedPattern_finite β C).toFinset)

/-- The `Finset.coe_biUnion` identity realizes `P_A` as the exact enlarged
union of the selected component patterns. -/
theorem planarEnlargedComponentTiles_coe (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.planarEnlargedComponentTiles β A : Set (HexVertex × HexVertex)) =
      h.planarEnlargedComponentPattern β A := by
  classical
  letI : Fintype h.Defect := Fintype.ofFinite _
  letI : Fintype h.overlapGraph.ConnectedComponent := Fintype.ofFinite _
  dsimp only [SosFinitePlanarHistory.planarEnlargedComponentTiles]
  rw [Finset.coe_biUnion]
  unfold SosFinitePlanarHistory.planarEnlargedComponentPattern
  ext e
  simp [Set.mem_iUnion, Set.mem_iUnion₂]

/-- The component-deletion history is summand-included in the exact finite
tile carrier `P_A`. The carrier is the finite union of selected patterns;
its coe equality is the `Finset.coe_biUnion` identity above
(§6.4 [`sec:sos-physical-limit`]). -/
theorem selectedPlanarHistory_summandIncluded_planarEnlargedComponentTiles
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.selectedPlanarHistory β A).summandIncluded β
      (h.planarEnlargedComponentTiles β A) := by
  exact h.selectedPlanarHistory_summandIncluded β A
    (h.planarEnlargedComponentTiles β A)
    (h.planarEnlargedComponentTiles_coe β A)

/-- Every selected planar component pattern stays inside its reference tiling.
The tube part is a positive-area closure in that same tiling. -/
theorem selectedPattern_subset_tiling (h : SosFinitePlanarHistory φ) (β : ℝ)
    (C : h.overlapGraph.ConnectedComponent) :
    h.selectedPattern β C ⊆ φ.tiling := by
  unfold SosFinitePlanarHistory.selectedPattern
  split_ifs with hlarge
  · exact fun _ he => h.componentTiles_subset_tiling C he
  · intro e he
    rcases he with htube | hbase
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp htube
      obtain ⟨p, _, hp⟩ := Set.mem_iUnion₂.mp hd
      simp only [SosFinitePlanarHistory.sliceTube, tilingClosure,
        Set.mem_setOf_eq] at hp
      exact hp.1
    · exact h.componentTiles_subset_tiling C hbase.1

/-- The union indexed by one enlarged component stays in the original tiling. -/
theorem planarEnlargedComponentPattern_subset_tiling (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) :
    h.planarEnlargedComponentPattern β A ⊆ φ.tiling := by
  intro e he
  obtain ⟨C, hC, heC⟩ := Set.mem_iUnion₂.mp he
  exact h.selectedPattern_subset_tiling β C heC

/-- Equality of all spins on one vertical column implies equality of its
source height, whose definition counts the two tails on that column. -/
theorem columnHeight_eq_of_column_eq (σ τ : Cube → Bool) (z : Square)
    (hcol : ∀ k : ℤ, σ (z.1, z.2, k) = τ (z.1, z.2, k)) :
    TiltedIsing.columnHeight σ z = TiltedIsing.columnHeight τ z := by
  unfold TiltedIsing.columnHeight
  have hpos : {k : ℤ | 0 ≤ k ∧ σ (z.1, z.2, k) = true} =
      {k : ℤ | 0 ≤ k ∧ τ (z.1, z.2, k) = true} := by
    ext k
    simp [hcol k]
  have hneg : {k : ℤ | k < 0 ∧ σ (z.1, z.2, k) = false} =
      {k : ℤ | k < 0 ∧ τ (z.1, z.2, k) = false} := by
    ext k
    simp [hcol k]
  rw [hpos, hneg]

end SosFinitePlanarHistory

/-- Planar confinement for a component of an arbitrary finite history.
`P` names the source enlarged pattern of `A`; its equality is the pattern
identification, and the proof does not assume `h.summandIncluded`. -/
theorem sosColumnCarrier_planarComponentConfinement (φ : PlanarFootprintReference)
    (P : SosPlanarHistoryPattern) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (h : SosFinitePlanarHistory φ) (A : (h.enlargedGraph β).ConnectedComponent)
    (hP : (P.tiles : Set (HexVertex × HexVertex)) =
      h.planarEnlargedComponentPattern β A) :
    ∃ hFaces : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hFaces
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hFaces
      (∀ c,
        SosFinitePlanarHistory.faceTile
            (columnReferenceFace φ.spin (c.1, c.2.1)) ∈ P.tiles →
        (h.intermediate.1 c ≠ φ.spin c ∨
          h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ P.tiles →
        (|TiltedIsing.columnHeight h.intermediate.1 z -
          TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z -
          TiltedIsing.columnHeight h.intermediate.1 z| ≤ 700 * P.tiles.card) := by
  have hPtiling : (P.tiles : Set (HexVertex × HexVertex)) ⊆ φ.tiling := by
    rw [hP]
    exact h.planarEnlargedComponentPattern_subset_tiling β A
  have hincluded := h.selectedPlanarHistory_summandIncluded β A P.tiles hP
  let hA := h.selectedPlanarHistory β A
  have hconf := sosColumnCarrier_planarConfinement φ P hPtiling β hR hA hincluded
  rcases hconf with ⟨hFaces, hbox, hbound⟩
  refine ⟨hFaces, ?_⟩
  constructor
  · intro c hface hchange j
    let z : Square := (c.1, c.2.1)
    have hface' : SosFinitePlanarHistory.faceTile
        (columnReferenceFace φ.spin z) ∈ h.planarEnlargedComponentPattern β A := by
      rw [← hP]
      simpa [z] using hface
    have hdelete := h.selectedPlanarHistory_eq_on_column β A z hR hface'
    have hmid : h.intermediate.1 c = hA.intermediate.1 c := by
      have hk := hdelete.1 c.2.2
      simpa [z] using hk
    have hfin : h.finalState.1 c = hA.finalState.1 c := by
      have hk := hdelete.2 c.2.2
      simpa [z] using hk
    rcases hchange with hout | hin
    · have hselected : hA.intermediate.1 c ≠ φ.spin c := by
        rw [← hmid]
        exact hout
      exact hbox c (Or.inl hselected) j
    · have hselected : hA.finalState.1 c ≠ hA.intermediate.1 c := by
        rw [← hfin, ← hmid]
        exact hin
      exact hbox c (Or.inr hselected) j
  · intro z hface
    have hdelete := h.selectedPlanarHistory_eq_on_column β A z hR (by
      rw [← hP]
      exact hface)
    have hmid := SosFinitePlanarHistory.columnHeight_eq_of_column_eq
      h.intermediate.1 hA.intermediate.1 z hdelete.1
    have hfinal := SosFinitePlanarHistory.columnHeight_eq_of_column_eq
      h.finalState.1 hA.finalState.1 z hdelete.2
    simpa [hmid, hfinal] using hbound z

end
end TiltedIsing.Impl.Sos

/-!
## `lem:sos-column-component#confinement`, planar clause

```lean
theorem sosColumnCarrier_planarComponentConfinement (φ : PlanarFootprintReference)
    (P : SosPlanarHistoryPattern) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (h : SosFinitePlanarHistory φ) (A : (h.enlargedGraph β).ConnectedComponent)
    (hP : (P.tiles : Set (HexVertex × HexVertex)) =
      h.planarEnlargedComponentPattern β A) :
    ∃ hFaces : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hFaces
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hFaces
      (∀ c,
        SosFinitePlanarHistory.faceTile
            (columnReferenceFace φ.spin (c.1, c.2.1)) ∈ P.tiles →
        (h.intermediate.1 c ≠ φ.spin c ∨
          h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ P.tiles →
        (|TiltedIsing.columnHeight h.intermediate.1 z -
          TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z -
          TiltedIsing.columnHeight h.intermediate.1 z| ≤ 700 * P.tiles.card)
```

* `h`, `β`, and `A` range over an arbitrary finite planar history and one of its enlarged components.
* `hP` identifies `P.tiles` with that component's exact enlarged union.
* The boxed cube changes and column displacement bounds apply to the original history on columns carried by `A`.
* The proof selects `h.selectedPlanarHistory β A`, proves `summandIncluded β P.tiles`, uses the single-summand confinement helper, and transfers by the A-level deletion equality.

The exact finite-carrier bridge used by this proof is:

```lean
theorem selectedPlanarHistory_summandIncluded_planarEnlargedComponentTiles
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.selectedPlanarHistory β A).summandIncluded β
      (h.planarEnlargedComponentTiles β A)
```

Its tile carrier is defined by finite `Finset.biUnion`; the proof of its
set-level identity rewrites with `Finset.coe_biUnion`.
-/
