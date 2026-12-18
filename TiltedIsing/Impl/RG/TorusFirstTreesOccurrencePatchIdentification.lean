-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationCanonicalAnchoring
public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchData
public import TiltedIsing.Impl.RG.TorusEntropyPatchesPlanarPattern
public import TiltedIsing.Impl.RG.TorusFatTransformationCarrier
import Mathlib.Tactic

/-! # Actual torus occurrence indices and canonical patch indices

For a cut-open torus pattern, each original edge occurrence has one black and one white
endpoint.  The canonical anchored selected-patch data enumerates exactly those endpoint
supports.  This module constructs the occurrence-to-patch equivalences and proves that they
preserve the actual quotient endpoints (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

noncomputable section

/-- The lifted black coordinate of an original edge occurrence of a torus pattern. -/
@[expose] noncomputable def torusFirstTreesCutOpenBlackOccurrenceCoordinate
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) : HexCoord :=
  (rgTorusCutOpenEdgeLift T a b
    ((rgTorusPatternIndexEquiv P).symm i).1).1.1

/-- The lifted white coordinate of an original edge occurrence of a torus pattern. -/
@[expose] noncomputable def torusFirstTreesCutOpenWhiteOccurrenceCoordinate
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) : HexCoord :=
  (rgTorusCutOpenEdgeLift T a b
    ((rgTorusPatternIndexEquiv P).symm i).1).2.1

/-- The cut-open black occurrence enumeration has precisely the black support of the actual
cut-open pattern. -/
theorem torusFirstTrees_cutOpenBlackOccurrence_range
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    Set.range (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P) =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord) := by
  classical
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  have hblack : Q.black =
      P.1.image (fun e => (rgTorusCutOpenEdgeLift T a b e).1.1) := by
    change ((P.1.image (rgTorusCutOpenEdgeLift T a b)).image
        (fun e => (e.1.1, e.2.1))).image Prod.fst = _
    rw [Finset.image_image, Finset.image_image]
    rfl
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [hblack]
    exact Finset.mem_image.mpr
      ⟨((rgTorusPatternIndexEquiv P).symm i).1,
        ((rgTorusPatternIndexEquiv P).symm i).2, rfl⟩
  · intro hx
    rw [hblack] at hx
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hx
    refine ⟨rgTorusPatternIndexEquiv P ⟨e, he⟩, ?_⟩
    simpa [torusFirstTreesCutOpenBlackOccurrenceCoordinate] using heq

/-- The cut-open white occurrence enumeration has precisely the white support of the actual
cut-open pattern. -/
theorem torusFirstTrees_cutOpenWhiteOccurrence_range
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    Set.range (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P) =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord) := by
  classical
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  have hwhite : Q.white =
      P.1.image (fun e => (rgTorusCutOpenEdgeLift T a b e).2.1) := by
    change ((P.1.image (rgTorusCutOpenEdgeLift T a b)).image
        (fun e => (e.1.1, e.2.1))).image Prod.snd = _
    rw [Finset.image_image, Finset.image_image]
    rfl
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [hwhite]
    exact Finset.mem_image.mpr
      ⟨((rgTorusPatternIndexEquiv P).symm i).1,
        ((rgTorusPatternIndexEquiv P).symm i).2, rfl⟩
  · intro hx
    rw [hwhite] at hx
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hx
    refine ⟨rgTorusPatternIndexEquiv P ⟨e, he⟩, ?_⟩
    simpa [torusFirstTreesCutOpenWhiteOccurrenceCoordinate] using heq

/-- The cut-open black occurrence coordinate projects to its original torus black endpoint. -/
theorem torusFirstTrees_cutOpenBlackOccurrence_quotient
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) :
    quotientHex (rgPeriodLattice T.basis)
        (blackVertex (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i)) =
      (rgTorusPatternBlackAt P i).val := by
  let e := (rgTorusPatternIndexEquiv P).symm i
  have hspec := rgTorusCutOpenEdgeLift_spec T a b e.1
  have hblack := congrArg (quotientHex (rgPeriodLattice T.basis))
    (torusEntropyPatches_cutOpenEdge_black_eq T a b e.1)
  simpa [e, torusFirstTreesCutOpenBlackOccurrenceCoordinate,
    rgTorusPatternBlackAt] using hblack.trans hspec.2.1

/-- The cut-open white occurrence coordinate projects to its original torus white endpoint. -/
theorem torusFirstTrees_cutOpenWhiteOccurrence_quotient
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) :
    quotientHex (rgPeriodLattice T.basis)
        (whiteVertex (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P i)) =
      (rgTorusPatternWhiteAt P i).val := by
  let e := (rgTorusPatternIndexEquiv P).symm i
  have hspec := rgTorusCutOpenEdgeLift_spec T a b e.1
  have hwhite := congrArg (quotientHex (rgPeriodLattice T.basis))
    (torusEntropyPatches_cutOpenEdge_white_eq T a b e.1)
  simpa [e, torusFirstTreesCutOpenWhiteOccurrenceCoordinate,
    rgTorusPatternWhiteAt] using hwhite.trans hspec.2.2

/-- Generic occurrence-to-patch bijection when both finite enumerations are injective and have
the same endpoint range. -/
noncomputable def torusFirstTreesOccurrencePatchEquiv
    {q n : ℕ} {X : Type} [DecidableEq X]
    (occurrence : Fin q → X) (patch : Fin n → X)
    (hocc : ∀ i, ∃ j, patch j = occurrence i)
    (hpatch : ∀ j, ∃ i, patch j = occurrence i)
    (hinjOccurrence : Function.Injective occurrence)
    (hinjPatch : Function.Injective patch) :
    Fin q ≃ Fin n where
  toFun i := Classical.choose (hocc i)
  invFun j := Classical.choose (hpatch j)
  left_inv i := hinjOccurrence
    ((Classical.choose_spec (hpatch (Classical.choose (hocc i)))).symm.trans
      (Classical.choose_spec (hocc i)))
  right_inv j := hinjPatch
    ((Classical.choose_spec (hocc (Classical.choose (hpatch j)))).trans
      (Classical.choose_spec (hpatch j)).symm)

/-- Canonical black patch index of an actual torus pattern occurrence, built from
`firstIntegrationCanonicalData` of its cut-open planar pattern. -/
noncomputable def torusFirstTreesCanonicalBlackOccurrencePatchEquiv
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching) :
    Fin (Fintype.card (RGTorusPatternEdgeIndex P)) ≃
      Fin (firstIntegrationCanonicalData L
        (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).1 := by
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  let S := (firstIntegrationCanonicalData L Q M).2.2
  let patch := fun j => quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black j))
  let occurrence := fun i => (rgTorusPatternBlackAt P i).val
  have hrange : Set.range S.black = (Q.black : Set HexCoord) :=
    firstTreeCanonicalData_black_range L Q M
  have hocc : ∀ i, ∃ j, patch j = occurrence i := by
    intro i
    have hi : torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i ∈ Q.black := by
      change torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i ∈
        (Q.black : Set HexCoord)
      rw [← torusFirstTrees_cutOpenBlackOccurrence_range T a b P]
      exact ⟨i, rfl⟩
    have hi' : torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i ∈ Set.range S.black := by
      rw [hrange]
      exact hi
    obtain ⟨j, hj⟩ := hi'
    refine ⟨j, ?_⟩
    calc
      patch j = quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black j)) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (blackVertex (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (blackVertex x))
              hj
      _ = occurrence i := torusFirstTrees_cutOpenBlackOccurrence_quotient T a b P i
  have hpatch : ∀ j, ∃ i, patch j = occurrence i := by
    intro j
    have hj : S.black j ∈ (Q.black : Set HexCoord) := by
      rw [← hrange]
      exact ⟨j, rfl⟩
    have hj' : S.black j ∈ Set.range
        (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P) := by
      rw [torusFirstTrees_cutOpenBlackOccurrence_range]
      simpa [Q] using hj
    obtain ⟨i, hi⟩ := hj'
    refine ⟨i, ?_⟩
    calc
      patch j = quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black j)) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (blackVertex (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P i)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (blackVertex x))
              hi.symm
      _ = occurrence i := torusFirstTrees_cutOpenBlackOccurrence_quotient T a b P i
  have hinjOccurrence : Function.Injective occurrence := by
    intro i j hij
    have hsub : rgTorusPatternBlackAt P i = rgTorusPatternBlackAt P j := by
      exact Subtype.ext hij
    have h := (rgTorusPatternPatchSupport P 1 (fun _ => none)).black_injective hsub
    exact h
  have hinjPatch : Function.Injective patch := by
    exact torusEntropyPatches_cutOpenBlackRange_projection_injective T a b P
      S.black S.black_injective hrange
  exact torusFirstTreesOccurrencePatchEquiv occurrence patch hocc hpatch
    hinjOccurrence hinjPatch

/-- The canonical black occurrence-to-patch bijection preserves the actual quotient endpoint. -/
theorem torusFirstTreesCanonicalBlackOccurrencePatchEquiv_endpoint
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) :
    quotientHex (rgPeriodLattice T.basis)
        (blackVertex (((firstIntegrationCanonicalData L
          (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).2.2.black)
            (torusFirstTreesCanonicalBlackOccurrencePatchEquiv L T a b P M i))) =
      (rgTorusPatternBlackAt P i).val := by
  classical
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  let S := (firstIntegrationCanonicalData L Q M).2.2
  let patch := fun j => quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black j))
  let occurrence := fun j => (rgTorusPatternBlackAt P j).val
  have hrange : Set.range S.black = (Q.black : Set HexCoord) :=
    firstTreeCanonicalData_black_range L Q M
  have hocc : ∀ i, ∃ j, patch j = occurrence i := by
    intro j
    have hj : torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P j ∈
        (Q.black : Set HexCoord) := by
      rw [← torusFirstTrees_cutOpenBlackOccurrence_range T a b P]
      exact ⟨j, rfl⟩
    have hj' : torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P j ∈
        Set.range S.black := by
      rw [hrange]
      exact hj
    obtain ⟨i', hi'⟩ := hj'
    refine ⟨i', ?_⟩
    calc
      patch i' = quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black i')) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (blackVertex (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P j)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (blackVertex x))
              hi'
      _ = occurrence j := torusFirstTrees_cutOpenBlackOccurrence_quotient T a b P j
  change patch (Classical.choose (hocc i)) = occurrence i
  exact Classical.choose_spec (hocc i)

/-- Canonical white patch index of an actual torus pattern occurrence, built from
`firstIntegrationCanonicalData` of its cut-open planar pattern. -/
noncomputable def torusFirstTreesCanonicalWhiteOccurrencePatchEquiv
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching) :
    Fin (Fintype.card (RGTorusPatternEdgeIndex P)) ≃
      Fin (firstIntegrationCanonicalData L
        (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).1 := by
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  let S := (firstIntegrationCanonicalData L Q M).2.2
  let patch := fun j => quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white j))
  let occurrence := fun i => (rgTorusPatternWhiteAt P i).val
  have hrange : Set.range S.white = (Q.white : Set HexCoord) :=
    firstTreeCanonicalData_white_range L Q M
  have hocc : ∀ i, ∃ j, patch j = occurrence i := by
    intro i
    have hi : torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P i ∈
        (Q.white : Set HexCoord) := by
      rw [← torusFirstTrees_cutOpenWhiteOccurrence_range T a b P]
      exact ⟨i, rfl⟩
    have hi' : torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P i ∈
        Set.range S.white := by
      rw [hrange]
      exact hi
    obtain ⟨j, hj⟩ := hi'
    refine ⟨j, ?_⟩
    calc
      patch j = quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white j)) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (whiteVertex (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P i)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (whiteVertex x))
              hj
      _ = occurrence i := torusFirstTrees_cutOpenWhiteOccurrence_quotient T a b P i
  have hpatch : ∀ j, ∃ i, patch j = occurrence i := by
    intro j
    have hj : S.white j ∈ (Q.white : Set HexCoord) := by
      rw [← hrange]
      exact ⟨j, rfl⟩
    have hj' : S.white j ∈ Set.range
        (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P) := by
      rw [torusFirstTrees_cutOpenWhiteOccurrence_range T a b P]
      simpa [Q] using hj
    obtain ⟨i, hi⟩ := hj'
    refine ⟨i, ?_⟩
    calc
      patch j = quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white j)) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (whiteVertex (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P i)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (whiteVertex x))
              hi.symm
      _ = occurrence i := torusFirstTrees_cutOpenWhiteOccurrence_quotient T a b P i
  have hinjOccurrence : Function.Injective occurrence := by
    intro i j hij
    have hsub : rgTorusPatternWhiteAt P i = rgTorusPatternWhiteAt P j := by
      exact Subtype.ext hij
    exact (rgTorusPatternPatchSupport P 1 (fun _ => none)).white_injective hsub
  have hinjPatch : Function.Injective patch := by
    exact torusEntropyPatches_cutOpenWhiteRange_projection_injective T a b P
      S.white S.white_injective hrange
  exact torusFirstTreesOccurrencePatchEquiv occurrence patch hocc hpatch
    hinjOccurrence hinjPatch

/-- The canonical white occurrence-to-patch bijection preserves the actual quotient endpoint. -/
theorem torusFirstTreesCanonicalWhiteOccurrencePatchEquiv_endpoint
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) :
    quotientHex (rgPeriodLattice T.basis)
        (whiteVertex (((firstIntegrationCanonicalData L
          (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).2.2.white)
            (torusFirstTreesCanonicalWhiteOccurrencePatchEquiv L T a b P M i))) =
      (rgTorusPatternWhiteAt P i).val := by
  classical
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  let S := (firstIntegrationCanonicalData L Q M).2.2
  let patch := fun j => quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white j))
  let occurrence := fun j => (rgTorusPatternWhiteAt P j).val
  have hrange : Set.range S.white = (Q.white : Set HexCoord) :=
    firstTreeCanonicalData_white_range L Q M
  have hocc : ∀ i, ∃ j, patch j = occurrence i := by
    intro j
    have hj : torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P j ∈
        (Q.white : Set HexCoord) := by
      change torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P j ∈
        (Q.white : Set HexCoord)
      rw [← torusFirstTrees_cutOpenWhiteOccurrence_range T a b P]
      exact ⟨j, rfl⟩
    have hj' : torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P j ∈
        Set.range S.white := by
      rw [hrange]
      exact hj
    obtain ⟨i', hi'⟩ := hj'
    refine ⟨i', ?_⟩
    calc
      patch i' = quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white i')) := rfl
      _ = quotientHex (rgPeriodLattice T.basis)
          (whiteVertex (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P j)) :=
            congrArg (fun x : HexCoord => quotientHex (rgPeriodLattice T.basis) (whiteVertex x))
              hi'
      _ = occurrence j := torusFirstTrees_cutOpenWhiteOccurrence_quotient T a b P j
  change patch (Classical.choose (hocc i)) = occurrence i
  exact Classical.choose_spec (hocc i)

end

/-! ## Statements

### Canonical black occurrence-to-patch bijection

Lean statement, verbatim:

```lean
noncomputable def torusFirstTreesCanonicalBlackOccurrencePatchEquiv
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching) :
    Fin (Fintype.card (RGTorusPatternEdgeIndex P)) ≃
      Fin (firstIntegrationCanonicalData L
        (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).1
```

- Torus pattern and cut: `T`, `a`, `b`, and `P` select the actual quotient-torus pattern and
  its canonical cut-open representative.
- Canonical patch data: `L` and the matching `M` occur in the actual
  `firstIntegrationCanonicalData L (torusEntropyPatches_cutOpenSelectedPattern T a b P) M`.
- Occurrence and patch indices: the domain is the actual pattern edge-occurrence enumeration;
  the codomain is the black index type of that canonical data.
- Construction: the equivalence is chosen by equality of the actual quotient black endpoint,
  using the full support ranges and both injectivity proofs.
- Source: the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; planar model
  `firstIntegrationCanonicalData L (firstNodePattern P) T`.
- Endpoint statement: `torusFirstTreesCanonicalBlackOccurrencePatchEquiv_endpoint` proves that
  the selected patch has the same quotient black endpoint as occurrence `i`.

### Canonical white occurrence-to-patch bijection

Lean statement, verbatim:

```lean
noncomputable def torusFirstTreesCanonicalWhiteOccurrencePatchEquiv
    (L : ℕ+) (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (M : Dimers.PlaneHoneycombMatching) :
    Fin (Fintype.card (RGTorusPatternEdgeIndex P)) ≃
      Fin (firstIntegrationCanonicalData L
        (torusEntropyPatches_cutOpenSelectedPattern T a b P) M).1
```

- The same actual torus pattern, cut-open representative and matching feed the canonical
  `firstIntegrationCanonicalData`.
- The domain enumerates the pattern's edge occurrences; the codomain is the canonical white
  index type. The endpoint theorem preserves the quotient white endpoint.
- The construction uses the exact white support range and the matching's injectivity.
- Source: the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
