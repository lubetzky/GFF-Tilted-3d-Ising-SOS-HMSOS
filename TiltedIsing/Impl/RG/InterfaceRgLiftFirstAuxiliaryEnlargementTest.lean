-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstEnlargementTest
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # The enlargement test on the auxiliary matching tilings -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The full ordered lift of a contained torus pattern is a subset of the
actual auxiliary tiling, including when a sorting direction is frozen. -/
theorem auxiliaryLiftFirst_EnlargementWindow_subset
    (S : InterfaceMatchingSector) (P : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
    (hP : P ⊆ canonicalMatchingTiles S.matching) :
    liftFirstEnlargementWindow P ⊆ surfacePlaquetteImage (auxiliaryReference S) := by
  rintro ⟨⟨p, b⟩, w⟩ ⟨ha, hb, hp⟩
  change b = true at hb
  subst b
  obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p w).mp ha
  have hc := (canonicalMatchingTiles_spec S.matching _ (hP hp)).2
  change edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i)) =
    S.matching.orientation (quotientHex _ (blackVertex p)) at hc
  rw [edgeOrientation_blackNeighbor] at hc
  rw [show auxiliaryReference S = matchingSurface S.planeMatching from rfl, matchingSurface_image]
  refine ⟨p, ?_⟩
  change (blackVertex p, whiteVertex (honeycombNeighborCoord p (S.planeMatching.val (blackVertex p)))) =
    (blackVertex p, whiteVertex (honeycombNeighborCoord p i))
  rw [hc]
  rfl

private theorem stackEnlargement_eq_union_of_longRows {n a b : ℕ+} {I : Type} [Fintype I]
    (T : Set (HexVertex × HexVertex)) (raw : Finset (PeriodicTile n a b))
    (J : I → StraightRow) (L R : ℝ) (hJ : ∀ i, L ≤ (J i).length) :
    periodicStackEnlargement n a b T raw (fun i => .inr (J i)) L R =
      (⋃ i, projectedTube n a b T (J i) R) ∪
        ((raw \ Finset.univ.biUnion (fun i => projectedPieceTiles n a b (.inr (J i)))) : Finset _) := by
  let pieces : I → StackCoverPiece := fun i => .inr (J i)
  have hret : retainedRows pieces L = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hJ i)
  have hrow (j : ↥(retainedRows pieces L)) : retainedRow pieces L j = J j.val :=
    (Sum.inr.inj (retainedRow_piece pieces L j)).symm
  change (⋃ j : ↥(retainedRows pieces L), projectedTube n a b T (retainedRow pieces L j) R) ∪
    (periodicRowRemainder n a b raw pieces L : Set _) = _
  have hTube : (⋃ j : ↥(retainedRows pieces L), projectedTube n a b T (retainedRow pieces L j) R) =
      ⋃ i, projectedTube n a b T (J i) R := by
    ext q
    simp only [Set.mem_iUnion, hrow]
    exact ⟨fun ⟨j, hq⟩ => ⟨j.val, hq⟩,
      fun ⟨i, hq⟩ => ⟨⟨i, by rw [hret]; exact Finset.mem_univ i⟩, hq⟩⟩
  rw [hTube, periodicRowRemainder, hret]
  ext q
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_univ, true_and, pieces]

/-- An exact reindexing of all the long rows preserves periodic stack
enlargement on any given tiling. -/
theorem liftFirstStackEnlargement_reindex {n a b : ℕ+} {I K : Type} [Fintype I] [Fintype K]
    (T : Set (HexVertex × HexVertex)) (raw : Finset (PeriodicTile n a b))
    (E : I ≃ K) (J : I → StraightRow) (L R : ℝ) (hJ : ∀ i, L ≤ (J i).length) :
    periodicStackEnlargement n a b T raw (fun i => .inr (J i)) L R =
      periodicStackEnlargement n a b T raw (fun k => .inr (J (E.symm k))) L R := by
  rw [stackEnlargement_eq_union_of_longRows T raw J L R hJ,
    stackEnlargement_eq_union_of_longRows T raw (fun k => J (E.symm k)) L R (fun k => hJ (E.symm k))]
  have hR : (⋃ i, projectedTube n a b T (J i) R) =
      ⋃ k, projectedTube n a b T (J (E.symm k)) R := by
    ext q
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨E i, by simpa only [Equiv.symm_apply_apply] using hi⟩,
      fun ⟨k, hk⟩ => ⟨E.symm k, hk⟩⟩
  have hRem : (Finset.univ.biUnion (fun i => projectedPieceTiles n a b (.inr (J i)))) =
      (Finset.univ.biUnion (fun k => projectedPieceTiles n a b (.inr (J (E.symm k))))) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨E i, by simpa only [Equiv.symm_apply_apply] using hi⟩,
      fun ⟨k, hk⟩ => ⟨E.symm k, hk⟩⟩
  rw [hR, hRem]

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). Both tilings
-- contain the same torus pattern. The raw tiles and retained pieces define
-- the enlargement. Containment in that pattern forces equality of the
-- enlarged patterns, irrespective of the physical period maps.
/-- The auxiliary enlargement test uses only the common pattern and the
same rows. It does not require any of the physical periods to agree. -/
theorem auxiliaryLiftFirstStackEnlargement_eq_of_subset {I : Type} [Fintype I]
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P raw : Finset (PeriodicTile n a b))
    (hM : P ⊆ canonicalMatchingTiles M) (hN : P ⊆ canonicalMatchingTiles N)
    (pieces : I → StackCoverPiece) (L R : ℝ) :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let em := periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S)) raw pieces L R
    let en := periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S')) raw pieces L R
    em ⊆ (P : Set _) → em = en := by
  intro S S' em en hs
  let W := liftFirstEnlargementWindow P
  have hwM : W ⊆ surfacePlaquetteImage (auxiliaryReference S) :=
    auxiliaryLiftFirst_EnlargementWindow_subset S P hM
  have hwN : W ⊆ surfacePlaquetteImage (auxiliaryReference S') :=
    auxiliaryLiftFirst_EnlargementWindow_subset S' P hN
  have row (j : ↥(retainedRows pieces L)) :
      projectedTube n a b (surfacePlaquetteImage (auxiliaryReference S)) (retainedRow pieces L j) R =
        projectedTube n a b (surfacePlaquetteImage (auxiliaryReference S')) (retainedRow pieces L j) R := by
    let J := retainedRow pieces L j
    have hcl : tilingClosure (surfacePlaquetteImage (auxiliaryReference S)) (rowBallUnion J R) ⊆ W := by
      intro e he
      refine ⟨(auxiliaryMatchingSurface_perfect S).1 _ he.1,
        (surfacePlaquetteImage_black_white _ he.1).1, hs ?_⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨e, he, rfl⟩⟩)
    have eq := tilingClosure_eq_of_subset_commonSet _ _ W (auxiliaryMatchingSurface_perfect S)
      (auxiliaryMatchingSurface_perfect S') hwM hwN _ (rowBallUnion_isOpen J R) hcl
    change projectPeriodicTile n a b '' tilingClosure (surfacePlaquetteImage (auxiliaryReference S)) (rowBallUnion J R) =
      projectPeriodicTile n a b '' tilingClosure (surfacePlaquetteImage (auxiliaryReference S')) (rowBallUnion J R)
    rw [eq]
  change (⋃ j : ↥(retainedRows pieces L), projectedTube n a b
      (surfacePlaquetteImage (auxiliaryReference S)) (retainedRow pieces L j) R) ∪
      (periodicRowRemainder n a b raw pieces L : Set _) = _
  rw [show (⋃ j : ↥(retainedRows pieces L), projectedTube n a b
        (surfacePlaquetteImage (auxiliaryReference S)) (retainedRow pieces L j) R) =
      ⋃ j : ↥(retainedRows pieces L), projectedTube n a b
        (surfacePlaquetteImage (auxiliaryReference S')) (retainedRow pieces L j) R
    from congrArg Set.iUnion (funext row)]
  rfl

end
end TiltedIsing.Impl.RG
