-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatches
public import TiltedIsing.Impl.RG.SelectedPatchPatternSupport

import Mathlib.Tactic

/-! # Cut-open quotient patterns as planar matching patterns

See the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. The cut-open representative of every labelled edge orbit
is a finite planar partial matching, in exactly the carrier expected by
the proved planar entropy and fat-coverage theorems.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- The lifted black triangle of an edge orbit has the black color. -/
theorem torusEntropyPatches_cutOpenEdge_black_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).1.2 = true := by
  have hs := rgTorusCutOpenEdgeLift_spec T a b e
  have h := congrArg Prod.snd hs.2.1
  simpa [quotientHex] using h.trans e.1.property

/-- The lifted white triangle of an edge orbit has the white color. -/
theorem torusEntropyPatches_cutOpenEdge_white_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).2.2 = false := by
  have hs := rgTorusCutOpenEdgeLift_spec T a b e
  have h := congrArg Prod.snd hs.2.2
  simp [quotientHex, rgTorusEdgeWhiteEndpoint, quotientNeighbor,
    e.1.property] at h ⊢
  exact h

/-- Replacing a lifted endpoint by its planar color constructor changes
only the redundant color coordinate. -/
theorem torusEntropyPatches_cutOpenEdge_black_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1 =
      (rgTorusCutOpenEdgeLift T a b e).1 :=
  Prod.ext rfl (torusEntropyPatches_cutOpenEdge_black_color T a b e).symm

/-- Replacing a lifted white endpoint by its planar color constructor
changes only the redundant color coordinate. -/
theorem torusEntropyPatches_cutOpenEdge_white_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    whiteVertex (rgTorusCutOpenEdgeLift T a b e).2.1 =
      (rgTorusCutOpenEdgeLift T a b e).2 :=
  Prod.ext rfl (torusEntropyPatches_cutOpenEdge_white_color T a b e).symm

/-- Distinct lifted pattern edges cannot have the same quotient black
endpoint, since the source torus pattern is a partial matching. -/
theorem torusEntropyPatches_cutOpen_black_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.1 =
      quotientHex (rgPeriodLattice T.basis) f.1) : e = f := by
  obtain ⟨lift, hlift, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨lift', hlift', rfl⟩ := Finset.mem_image.mp hf
  have hspec := rgTorusCutOpenEdgeLift_spec T a b lift
  have hspec' := rgTorusCutOpenEdgeLift_spec T a b lift'
  have hblack : lift.1.1 = lift'.1.1 := hspec.2.1.symm.trans (h.trans hspec'.2.1)
  have hm₁ : lift.1.1 ∈ rgTorusEdgeOrbitSupport lift := by
    simp [rgTorusEdgeOrbitSupport]
  have hm₂ : lift.1.1 ∈ rgTorusEdgeOrbitSupport lift' := by
    simp [rgTorusEdgeOrbitSupport, hblack]
  have hgeq : lift = lift' := by
    by_contra hne
    have hdis := P.2.2.1 lift hlift lift' hlift' hne
    exact (Finset.disjoint_left.mp hdis) hm₁ hm₂
  subst lift'
  rfl

/-- Distinct lifted pattern edges cannot have the same quotient white
endpoint, since the source torus pattern is a partial matching. -/
theorem torusEntropyPatches_cutOpen_white_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.2 =
      quotientHex (rgPeriodLattice T.basis) f.2) : e = f := by
  obtain ⟨lift, hlift, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨lift', hlift', rfl⟩ := Finset.mem_image.mp hf
  have hspec := rgTorusCutOpenEdgeLift_spec T a b lift
  have hspec' := rgTorusCutOpenEdgeLift_spec T a b lift'
  have hwhite : rgTorusEdgeWhiteEndpoint lift =
      rgTorusEdgeWhiteEndpoint lift' := hspec.2.2.symm.trans (h.trans hspec'.2.2)
  have hm₁ : rgTorusEdgeWhiteEndpoint lift ∈ rgTorusEdgeOrbitSupport lift := by
    simp [rgTorusEdgeOrbitSupport]
  have hm₂ : rgTorusEdgeWhiteEndpoint lift ∈ rgTorusEdgeOrbitSupport lift' := by
    simp [rgTorusEdgeOrbitSupport, hwhite]
  have hgeq : lift = lift' := by
    by_contra hne
    have hdis := P.2.2.1 lift hlift lift' hlift' hne
    exact (Finset.disjoint_left.mp hdis) hm₁ hm₂
  subst lift'
  rfl

/-- The cut-open representatives of a torus pattern, expressed in planar
black/white coordinate form for the planar selected-patch theorems
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
@[expose] noncomputable def torusEntropyPatches_cutOpenSelectedPattern
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    SelectedPatchPattern := by
  classical
  let E := rgTorusCutOpenPlanarEdges T a b P
  obtain ⟨hadj, hmatch⟩ := rgTorusCutOpenPlanarEdges_matching T a b P
  refine ⟨E.image (fun e => (e.1.1, e.2.1)), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g, hg, hgf⟩ := Finset.mem_image.mp hf
    subst f
    have hLift : rgTorusCutOpenEdgeLift T a b g ∈ E :=
      Finset.mem_image.mpr ⟨g, hg, rfl⟩
    rw [torusEntropyPatches_cutOpenEdge_black_eq T a b g,
      torusEntropyPatches_cutOpenEdge_white_eq T a b g]
    exact hadj _ hLift
  · intro e he f hf hfirst
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hf'
    have hLift : rgTorusCutOpenEdgeLift T a b g ∈ E :=
      Finset.mem_image.mpr ⟨g, hg, rfl⟩
    have hLift' : rgTorusCutOpenEdgeLift T a b g' ∈ E :=
      Finset.mem_image.mpr ⟨g', hg', rfl⟩
    have hblack : (rgTorusCutOpenEdgeLift T a b g).1 =
        (rgTorusCutOpenEdgeLift T a b g').1 := by
      exact Prod.ext hfirst
        ((torusEntropyPatches_cutOpenEdge_black_color T a b g).trans
          (torusEntropyPatches_cutOpenEdge_black_color T a b g').symm)
    exact congrArg (fun z : HexVertex × HexVertex => (z.1.1, z.2.1))
      (hmatch _ hLift _ hLift' (Or.inl hblack))
  · intro e he f hf hlast
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hf'
    have hLift : rgTorusCutOpenEdgeLift T a b g ∈ E :=
      Finset.mem_image.mpr ⟨g, hg, rfl⟩
    have hLift' : rgTorusCutOpenEdgeLift T a b g' ∈ E :=
      Finset.mem_image.mpr ⟨g', hg', rfl⟩
    have hwhite : (rgTorusCutOpenEdgeLift T a b g).2 =
        (rgTorusCutOpenEdgeLift T a b g').2 := by
      exact Prod.ext hlast
        ((torusEntropyPatches_cutOpenEdge_white_color T a b g).trans
          (torusEntropyPatches_cutOpenEdge_white_color T a b g').symm)
    exact congrArg (fun z : HexVertex × HexVertex => (z.1.1, z.2.1))
      (hmatch _ hLift _ hLift' (Or.inr (Or.inr (Or.inr hwhite))))

/-- Projection of the black endpoint map is injective when its range is
the black support of the cut-open planar pattern. -/
theorem torusEntropyPatches_cutOpenBlackRange_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n : ℕ} (B : Fin n → HexCoord) (hBinj : Function.Injective B)
    (hB : Set.range B =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord)) :
    Function.Injective (fun i =>
      quotientHex (rgPeriodLattice T.basis) (blackVertex (B i))) := by
  intro i j hij
  have hiRange : B i ∈ Set.range B := ⟨i, rfl⟩
  have hjRange : B j ∈ Set.range B := ⟨j, rfl⟩
  rw [hB] at hiRange hjRange
  have hiBlack : B i ∈ (torusEntropyPatches_cutOpenSelectedPattern T a b P).black :=
    Finset.mem_coe.mp hiRange
  have hjBlack : B j ∈ (torusEntropyPatches_cutOpenSelectedPattern T a b P).black :=
    Finset.mem_coe.mp hjRange
  rw [SelectedPatchPattern.black] at hiBlack hjBlack
  obtain ⟨e, he, hecoord⟩ := Finset.mem_image.mp hiBlack
  obtain ⟨f, hf, hfcoord⟩ := Finset.mem_image.mp hjBlack
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨e, heP, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hg'
  have hblackcoord :
      quotientHex (rgPeriodLattice T.basis)
          (blackVertex ((rgTorusCutOpenEdgeLift T a b e).1.1)) =
        quotientHex (rgPeriodLattice T.basis)
          (blackVertex ((rgTorusCutOpenEdgeLift T a b f).1.1)) := by
    change quotientHex (rgPeriodLattice T.basis) (blackVertex (B i)) =
      quotientHex (rgPeriodLattice T.basis) (blackVertex (B j)) at hij
    rw [← hecoord, ← hfcoord] at hij
    exact hij
  have hlift : rgTorusCutOpenEdgeLift T a b e =
      rgTorusCutOpenEdgeLift T a b f :=
    torusEntropyPatches_cutOpen_black_projection_injective T a b P
      (Finset.mem_image.mpr ⟨e, heP, rfl⟩)
      (Finset.mem_image.mpr ⟨f, hfP, rfl⟩) (by
        simpa [torusEntropyPatches_cutOpenEdge_black_eq] using hblackcoord)
  have hcoords := congrArg (fun e : HexVertex × HexVertex => e.1.1) hlift
  exact hBinj (hecoord.symm.trans (hcoords.trans hfcoord))

/-- Projection of the white endpoint map is injective when its range is
the white support of the cut-open planar pattern. -/
theorem torusEntropyPatches_cutOpenWhiteRange_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n : ℕ} (W : Fin n → HexCoord) (hWinj : Function.Injective W)
    (hW : Set.range W =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    Function.Injective (fun i =>
      quotientHex (rgPeriodLattice T.basis) (whiteVertex (W i))) := by
  intro i j hij
  have hiRange : W i ∈ Set.range W := ⟨i, rfl⟩
  have hjRange : W j ∈ Set.range W := ⟨j, rfl⟩
  rw [hW] at hiRange hjRange
  have hiWhite : W i ∈ (torusEntropyPatches_cutOpenSelectedPattern T a b P).white :=
    Finset.mem_coe.mp hiRange
  have hjWhite : W j ∈ (torusEntropyPatches_cutOpenSelectedPattern T a b P).white :=
    Finset.mem_coe.mp hjRange
  rw [SelectedPatchPattern.white] at hiWhite hjWhite
  obtain ⟨e, he, hecoord⟩ := Finset.mem_image.mp hiWhite
  obtain ⟨f, hf, hfcoord⟩ := Finset.mem_image.mp hjWhite
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨e, heP, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hg'
  have hwhitecoord :
      quotientHex (rgPeriodLattice T.basis)
          (whiteVertex ((rgTorusCutOpenEdgeLift T a b e).2.1)) =
        quotientHex (rgPeriodLattice T.basis)
          (whiteVertex ((rgTorusCutOpenEdgeLift T a b f).2.1)) := by
    change quotientHex (rgPeriodLattice T.basis) (whiteVertex (W i)) =
      quotientHex (rgPeriodLattice T.basis) (whiteVertex (W j)) at hij
    rw [← hecoord, ← hfcoord] at hij
    exact hij
  have hlift : rgTorusCutOpenEdgeLift T a b e =
      rgTorusCutOpenEdgeLift T a b f :=
    torusEntropyPatches_cutOpen_white_projection_injective T a b P
      (Finset.mem_image.mpr ⟨e, heP, rfl⟩)
      (Finset.mem_image.mpr ⟨f, hfP, rfl⟩) (by
        simpa [torusEntropyPatches_cutOpenEdge_white_eq] using hwhitecoord)
  have hcoords := congrArg (fun e : HexVertex × HexVertex => e.2.1) hlift
  exact hWinj (hecoord.symm.trans (hcoords.trans hfcoord))

/-- Reindex a planar selected-patch support by its quotient endpoint maps,
retaining its patch labels on the actual torus vertices. -/
@[expose] noncomputable def torusEntropyPatches_quotientPatchSupport
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    RGTorusPatchSupport T n t := by
  classical
  refine ⟨
    (fun i => ⟨quotientHex (rgPeriodLattice T.basis)
      (blackVertex (S.black i)), ?_⟩),
    (fun i => ⟨quotientHex (rgPeriodLattice T.basis)
      (whiteVertex (S.white i)), ?_⟩),
    ?_, ?_, S.patch⟩
  · simp [quotientHex, blackVertex]
  · simp [quotientHex, whiteVertex]
  · intro i j hij
    apply torusEntropyPatches_cutOpenBlackRange_projection_injective
      T a b P S.black S.black_injective hB
    exact congrArg Subtype.val hij
  · intro i j hij
    apply torusEntropyPatches_cutOpenWhiteRange_projection_injective
      T a b P S.white S.white_injective hW
    exact congrArg Subtype.val hij

/-- The planar tiles of the converted cut-open pattern are exactly the
finite quotient-edge lifts, so region fatness estimates transfer without
a change of carrier. -/
theorem torusEntropyPatches_cutOpenSelectedPattern_tiles
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles =
      rgTorusCutOpenPlanarEdges T a b P := by
  classical
  change Finset.image (fun e => (blackVertex e.1, whiteVertex e.2))
      (Finset.image (fun e => (e.1.1, e.2.1))
        (rgTorusCutOpenPlanarEdges T a b P)) =
    rgTorusCutOpenPlanarEdges T a b P
  rw [Finset.image_image]
  calc
    _ = (rgTorusCutOpenPlanarEdges T a b P).image id := by
      apply Finset.image_congr
      intro e he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      exact Prod.ext
        (torusEntropyPatches_cutOpenEdge_black_eq T a b g)
        (torusEntropyPatches_cutOpenEdge_white_eq T a b g)
    _ = rgTorusCutOpenPlanarEdges T a b P := Finset.image_id

end TiltedIsing.Impl.RG

end

/-!
## Statement — `torusEntropyPatches_cutOpenSelectedPattern`

Lean definition, verbatim:

```lean
noncomputable def torusEntropyPatches_cutOpenSelectedPattern
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    SelectedPatchPattern
```

* Torus quotient and pattern: `T` and `P` index the orientation-labelled edge orbits.
* Cut representatives: `a` and `b` set the translated half-open fundamental cell.
* Planar carrier: each labelled orbit is represented once by `rgTorusCutOpenEdgeLift`, then expressed in black/white planar coordinates.
* Matching conditions: adjacency and endpoint uniqueness are inherited from the finite quotient matching via `rgTorusCutOpenPlanarEdges_matching`.
* Source mapping: the finite planar matching used by `lem:fat-coverage` and `lem:entropy-patch`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenEdge_black_color`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenEdge_black_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).1.2 = true
```

* Torus, translated cell, and labelled edge orbit: `T`, `a`, `b`, and `e`.
* Black color of the lifted first endpoint: the conclusion.
* Source mapping: color preservation for the cut-open representative, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenEdge_white_color`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenEdge_white_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).2.2 = false
```

* Torus, translated cell, and labelled edge orbit: `T`, `a`, `b`, and `e`.
* White color of the lifted second endpoint: the conclusion.
* Source mapping: color preservation for the cut-open representative, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenEdge_black_eq`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenEdge_black_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1 =
      (rgTorusCutOpenEdgeLift T a b e).1
```

* Lifted edge data: `T`, `a`, `b`, and `e`.
* Equality of the canonical black vertex with the color-indexed endpoint: the conclusion.
* Source mapping: finite planar endpoint conversion, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenEdge_white_eq`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenEdge_white_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    whiteVertex (rgTorusCutOpenEdgeLift T a b e).2.1 =
      (rgTorusCutOpenEdgeLift T a b e).2
```

* Lifted edge data: `T`, `a`, `b`, and `e`.
* Equality of the canonical white vertex with the color-indexed endpoint: the conclusion.
* Source mapping: finite planar endpoint conversion, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpen_black_projection_injective`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpen_black_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.1 =
      quotientHex (rgPeriodLattice T.basis) f.1) : e = f
```

* Cut-open finite edges and membership: `T`, `a`, `b`, `P`, `e`, `f`, `he`, and `hf`.
* Equality of quotient black endpoints: `h`.
* Edge equality: the conclusion, from matching disjointness.
* Source mapping: finite quotient-to-planar representative correspondence, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpen_white_projection_injective`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpen_white_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.2 =
      quotientHex (rgPeriodLattice T.basis) f.2) : e = f
```

* Cut-open finite edges and membership: `T`, `a`, `b`, `P`, `e`, `f`, `he`, and `hf`.
* Equality of quotient white endpoints: `h`.
* Edge equality: the conclusion, from matching disjointness.
* Source mapping: finite quotient-to-planar representative correspondence, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenBlackRange_projection_injective`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenBlackRange_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n : ℕ} (B : Fin n → HexCoord) (hBinj : Function.Injective B)
    (hB : Set.range B =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord)) :
    Function.Injective (fun i =>
      quotientHex (rgPeriodLattice T.basis) (blackVertex (B i)))
```

* Planar black enumeration and its injectivity: `B` and `hBinj`.
* Exact range identification with the cut-open selected pattern: `hB`.
* Injectivity after quotient projection: the conclusion.
* Source mapping: uniqueness of quotient black vertices in the matching, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenWhiteRange_projection_injective`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenWhiteRange_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n : ℕ} (W : Fin n → HexCoord) (hWinj : Function.Injective W)
    (hW : Set.range W =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    Function.Injective (fun i =>
      quotientHex (rgPeriodLattice T.basis) (whiteVertex (W i)))
```

* Planar white enumeration and its injectivity: `W` and `hWinj`.
* Exact range identification with the cut-open selected pattern: `hW`.
* Injectivity after quotient projection: the conclusion.
* Source mapping: uniqueness of quotient white vertices in the matching, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_quotientPatchSupport`

Lean definition, verbatim:

```lean
noncomputable def torusEntropyPatches_quotientPatchSupport
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    RGTorusPatchSupport T n t
```

* Cut-open pattern and planar selected support: `T`, `a`, `b`, `P`, and `S`.
* Exact endpoint-range correspondences: `hB` and `hW`.
* Quotient support with shared patch labels: the result; endpoint injectivity follows from matching disjointness.
* Source mapping: transport of selected square blocks to quotient vertices, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_cutOpenSelectedPattern_tiles`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenSelectedPattern_tiles
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles =
      rgTorusCutOpenPlanarEdges T a b P
```

* Inputs `T`, `a`, `b`, and `P` specify the quotient torus, cut, and pattern.
* Conclusion: converting each lifted edge orbit to planar black/white coordinates reproduces exactly the finite cut-open matching as tiles.
* Source mapping: the finite planar matching step in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

-/

/-!
## Statements — cut-open endpoint coordinates

### `torusEntropyPatches_cutOpenEdge_black_color`

```lean
theorem torusEntropyPatches_cutOpenEdge_black_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).1.2 = true
```

* `T`, `a`, `b`, and `e` specify the torus, translated cut, and labelled edge orbit.
* Conclusion: its lifted first endpoint is black, by projection to the black quotient endpoint.

### `torusEntropyPatches_cutOpenEdge_white_color`

```lean
theorem torusEntropyPatches_cutOpenEdge_white_color
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    (rgTorusCutOpenEdgeLift T a b e).2.2 = false
```

* Inputs specify the same quotient edge lift.
* Conclusion: the lifted second endpoint is white, by the quotient-neighbor color rule.

### `torusEntropyPatches_cutOpenEdge_black_eq`

```lean
theorem torusEntropyPatches_cutOpenEdge_black_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1 =
      (rgTorusCutOpenEdgeLift T a b e).1
```

* Inputs specify the quotient edge lift.
* Conclusion: its first endpoint is the planar `blackVertex` of its coordinate.

### `torusEntropyPatches_cutOpenEdge_white_eq`

```lean
theorem torusEntropyPatches_cutOpenEdge_white_eq
    (T : RGTorusShape) (a b : ℝ) (e : RGTorusEdgeOrbit T) :
    whiteVertex (rgTorusCutOpenEdgeLift T a b e).2.1 =
      (rgTorusCutOpenEdgeLift T a b e).2
```

* Inputs specify the quotient edge lift.
* Conclusion: its second endpoint is the planar `whiteVertex` of its coordinate.

-/

/-!
## Statements — quotient endpoint uniqueness

### `torusEntropyPatches_cutOpen_black_projection_injective`

```lean
theorem torusEntropyPatches_cutOpen_black_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.1 =
      quotientHex (rgPeriodLattice T.basis) f.1) : e = f
```

* `T`, `a`, `b`, and `P` fix the torus, translated cut, and quotient matching.
* `he` and `hf` place both finite lifted edges in the cut-open pattern.
* `h` identifies their projected black endpoints.
* Conclusion: the original labelled edge orbits, and hence their chosen lifts, agree.

### `torusEntropyPatches_cutOpen_white_projection_injective`

```lean
theorem torusEntropyPatches_cutOpen_white_projection_injective
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {e f : HexVertex × HexVertex}
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hf : f ∈ rgTorusCutOpenPlanarEdges T a b P)
    (h : quotientHex (rgPeriodLattice T.basis) e.2 =
      quotientHex (rgPeriodLattice T.basis) f.2) : e = f
```

* Inputs identify two cut-open lifted edges and their projected white endpoints.
* Conclusion: the quotient partial-matching condition forces the lifts to agree.

-/
