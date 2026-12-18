-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverIncidence
public import TiltedIsing.Impl.Sos.SosWitnessConnectivity

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

noncomputable section

local instance sosStackCoverTheoremTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  sosWitnessConnectivityTileDecidableEq n Θ₁ Θ₂

/-- The history-determined finite quotient cover data for one carried component
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). Pieces are indexed by the actual nonempty singleton and
straight-row incidences; `cover` records exact coverage of the periodic component footprint. -/
structure SosStackCoverWitness {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) where
  covers : (sosStackCoverComponentPeriodicTiles h C) =
    Finset.univ.biUnion (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i))
  count : (Fintype.card (SosStackCoverActualPieceIndex h C) : ℝ) ≤
    75 * sosComponentTotalExcess h C
  multiplicity : ∀ t ∈ sosStackCoverComponentPeriodicTiles h C,
    (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
      t ∈ projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)).card ≤ 50
  rowsInReference : ∀ i J,
    sosStackCoverComponentPeriodicPieces h C i = .inr J →
      (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1
  rowsProjectInjectively : ∀ i J,
    sosStackCoverComponentPeriodicPieces h C i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)

/-- The connected component footprint has a history-determined singleton/straight-row cover with
piece count at most 75 times its total excess, quotient multiplicity at most fifty, and rows whose
lifts project injectively. The witness is the canonical choice of one singleton or row for every
actual history incidence (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCover {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverWitness h C := by
  classical
  let pieces := sosStackCoverComponentPeriodicPieces h C
  let T := sosStackCoverComponentPeriodicTiles h C
  have hcount := sosStackCover_coverCountMultiplicity h C
  refine ⟨?_, hcount.1, ?_, ?_, ?_⟩
  · simpa [T, pieces, sosStackCoverComponentPeriodicTiles,
      sosStackCoverComponentPeriodicPieces] using
      sosStackCover_componentTiles_eq_chosenPieces h C
  · intro t ht
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp ht
    let g := sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)
    have hg : Function.Injective g := sosStackCoverTileToPeriodicTile_injective
    let A := sosStackCoverIncidenceOfComponent h C
    have hfilters :
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          t ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)) =
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          s ∈ A.piece i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change t ∈ projectedPieceTiles n Θ₁ Θ₂
          (sosStackCoverActualPieceRow h C i) ↔
        s ∈ sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)
      have hrow := sosStackCoverActualPieceRow_occurrence_eq h C i
      constructor
      · intro htPiece
        rw [← hrow] at htPiece
        obtain ⟨s', hs', hEq⟩ := Finset.mem_image.mp htPiece
        have hsEq : s' = s := hg (hEq.trans hst.symm)
        simpa [hsEq] using hs'
      · intro hsPiece
        rw [← hrow]
        exact Finset.mem_image.mpr ⟨s, hsPiece, hst⟩
    have hcard := congrArg Finset.card hfilters
    rw [hcard]
    exact hcount.2 s
  · intro i J hrow
    exact sosStackCoverActualPieceRow_subset h C i J hrow
  · intro i J hrow
    exact sosStackCoverActualPieceRow_injective h C i J hrow

/-!
## `sosStackCover`

Lean statement:

```lean
theorem sosStackCover {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverWitness h C
```

* `h` and `C` are the carried history and one of its connected components (Lemma 3.20 [`lem:sos-stack-cover`]).
* `SosStackCoverWitness.covers` is the exact cover of the component footprint by the
  history-indexed singleton and straight-row pieces (the proof of Lemma 3.20 [`lem:sos-stack-cover`]).
* `SosStackCoverWitness.count` gives at most `75 * E` pieces, with `E` the component excess
  (the proof of Lemma 3.20 [`lem:sos-stack-cover`]).
* `SosStackCoverWitness.multiplicity` bounds every covered quotient tile by fifty occurrences
  (the proof of Lemma 3.20 [`lem:sos-stack-cover`]).
* `rowsInReference` and `rowsProjectInjectively` give the row-in-reference and quotient-lift
  clauses (the proof of Lemma 3.20 [`lem:sos-stack-cover`]).
* The piece family is the fixed `sosStackCoverComponentPeriodicPieces h C`; it is selected from
  the history occurrences by `sosStackCoverActualPieceRow`, so no extra witness or premise is
  introduced.
* The numeric coefficient is the explicit bound 75 obtained from the source's absolute
  multiplicity constants; the conclusion uses the canonical `Interface.historyFootprint` via
  `sosStackCoverComponentFaceTiles`.

-/

end

end TiltedIsing.Impl.Sos

end
