-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReferenceTranslation
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness
import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
import TiltedIsing.Impl.RG.CanonicalReferenceTranslation
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTubeIntrinsic
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargementTest

/-! # Translation of the exact periodic row enlargement for lift-first references -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b
local instance enlargementTileDecEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

private theorem surfaceTiles_translate (u : Cube) (σ : Cube → Bool) :
    surfacePlaquetteImage (physicalInterfaceCubeTranslate u σ) =
      translatedEdge (diagProj u) '' surfacePlaquetteImage σ := by
  have read (c : Cube) (i : Fin 3) :
      IsSurfacePlaquette (physicalInterfaceCubeTranslate u σ) (c + u) i ↔
        IsSurfacePlaquette σ c i := by
    change (σ (c + u - u) = true ∧ σ (c + u + TiltedIsing.unitVec i - u) = false) ↔ _
    rw [add_sub_cancel_right, add_right_comm c u, add_sub_cancel_right]
    rfl
  ext e
  constructor
  · rintro ⟨⟨⟨c, i⟩, h⟩, rfl⟩
    let d := c - u
    have hd : d + u = c := sub_add_cancel _ _
    have h' : IsSurfacePlaquette (physicalInterfaceCubeTranslate u σ) (d + u) i := hd.symm ▸ h
    refine ⟨plaquetteEdge d i, ⟨⟨(d, i), (read d i).mp h'⟩, rfl⟩, ?_⟩
    change translatedEdge (diagProj u) (plaquetteEdge d i) = plaquetteEdge c i
    rw [← hd, plaquetteEdge_translate]
    rfl
  · rintro ⟨_, ⟨⟨⟨c, i⟩, h⟩, rfl⟩, rfl⟩
    refine ⟨⟨(c + u, i), (read c i).mpr h⟩, ?_⟩
    exact plaquetteEdge_translate c u i

private theorem translatedTube (t : HexCoord) (φ : Set (HexVertex × HexVertex)) (J : StraightRow) (R : ℝ) :
    projectedTube n a b (translatedEdge (sortingTranslation t) '' φ)
      (translatedRow (sortingTranslation t) J) R =
      canonicalTileTranslation n a b t '' projectedTube n a b φ J R := by
  let d := sortingTranslation t
  have read (e : HexVertex × HexVertex) :
      translatedEdge d e ∈ straightTube (translatedEdge d '' φ) (translatedRow d J) R ↔
        e ∈ straightTube φ J R := by
    rw [straightTube, straightTube, mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _),
      mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _)]
    refine and_congr (edgeTranslationEquiv d).injective.mem_set_image ?_
    constructor
    · rintro ⟨x, hx, h⟩
      let y := x - realHex d
      have hy : y + realHex d = x := sub_add_cancel _ _
      exact ⟨y, (lozengeRegion_translate_mem d e y).mp (hy.symm ▸ hx),
        (rowBallUnion_translate_mem d J R y).mp (hy.symm ▸ h)⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x + realHex d, (lozengeRegion_translate_mem d e x).mpr hx,
        (rowBallUnion_translate_mem d J R x).mpr h⟩
  change projectPeriodicTile n a b '' straightTube (translatedEdge d '' φ) (translatedRow d J) R =
    canonicalTileTranslation n a b t '' (projectPeriodicTile n a b '' straightTube φ J R)
  ext q
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨f, rfl⟩ := (edgeTranslationEquiv d).surjective e
    exact ⟨projectPeriodicTile n a b f, ⟨f, (read f).mp he, rfl⟩,
      (physicalProjection_translate t f).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨translatedEdge d e, (read e).mpr he, physicalProjection_translate t e⟩

private theorem allLongRows_read {I : Type} [Fintype I]
    (φ : Set (HexVertex × HexVertex)) (W : Finset (PeriodicTile n a b))
    (J : I → StraightRow) (L R : ℝ) (hJ : ∀ i, L ≤ (J i).length) :
    periodicStackEnlargement n a b φ W (fun i => .inr (J i)) L R =
      (⋃ i, projectedTube n a b φ (J i) R) ∪
        ((W \ Finset.univ.biUnion (fun i => projectedPieceTiles n a b (.inr (J i)))) : Finset _) := by
  let pieces : I → StackCoverPiece := fun i => .inr (J i)
  have hret : retainedRows pieces L = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hJ i)
  have hrow (j : ↥(retainedRows pieces L)) : retainedRow pieces L j = J j.val :=
    (Sum.inr.inj (retainedRow_piece pieces L j)).symm
  change (⋃ j : ↥(retainedRows pieces L), projectedTube n a b φ (retainedRow pieces L j) R) ∪
    (periodicRowRemainder n a b W pieces L : Set _) = _
  have hTube : (⋃ j : ↥(retainedRows pieces L), projectedTube n a b φ (retainedRow pieces L j) R) =
      ⋃ i, projectedTube n a b φ (J i) R := by
    ext q
    simp only [Set.mem_iUnion, hrow]
    exact ⟨fun ⟨j, hq⟩ => ⟨j.val, hq⟩,
      fun ⟨i, hq⟩ => ⟨⟨i, by rw [hret]; exact Finset.mem_univ i⟩, hq⟩⟩
  rw [hTube, periodicRowRemainder, hret]

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- On the actual translated reference the periodic row enlargement is
-- the exact translate of the original union of tubes and uncovered tiles.
theorem auxiliaryLiftFirst_torusStackEnlargement_translate (hn : 3 ≤ (n : ℕ))
    (t : HexCoord) (M : HoneycombTorusMatching Λ)
    {I : Type} [Fintype I] (W : Finset (PeriodicTile n a b))
    (J : I → StraightRow) (L R : ℝ) (hJ : ∀ i, L ≤ (J i).length) :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching t M)
    periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S'))
      (canonicalPatternTranslation t W) (fun i => .inr (translatedRow (sortingTranslation t) (J i))) L R =
        canonicalTileTranslation n a b t ''
          periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S))
            W (fun i => .inr (J i)) L R := by
  intro S S'
  obtain ⟨v, hv, h, _⟩ := auxiliaryLiftFirst_torusReference_translate hn t M
  let u := -v
  have hu : diagProj u = sortingTranslation t := by
    have h := congrArg Neg.neg hv
    simpa [u, diagProj, sub_eq_add_neg, add_comm] using h
  have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' := by
    funext c
    simpa [u, physicalInterfaceCubeTranslate] using (h c).symm
  have hφ : surfacePlaquetteImage (auxiliaryReference S') =
      translatedEdge (sortingTranslation t) '' surfacePlaquetteImage (auxiliaryReference S) := by
    rw [← hσ, surfaceTiles_translate, hu]
  let e := canonicalTileTranslation n a b t
  let d := sortingTranslation t
  let J' (i : I) := translatedRow d (J i)
  have hJ' (i : I) : L ≤ (J' i).length := hJ i
  have piece (i : I) :
      projectedPieceTiles n a b (.inr (J' i)) = (projectedPieceTiles n a b (.inr (J i))).map e.toEmbedding := by
    simp only [projectedPieceTiles]
    have hJtiles : (J' i).tiles = (J i).tiles.map (edgeTranslationEquiv d).toEmbedding :=
      translatedRow_tiles _ _
    rw [hJtiles, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    apply congrArg (fun f : (HexVertex × HexVertex) → PeriodicTile n a b => (J i).tiles.image f)
    funext q
    exact physicalProjection_translate t q
  rw [allLongRows_read _ _ _ _ _ hJ, allLongRows_read _ _ _ _ _ hJ', hφ, Set.image_union]
  have rem : Finset.univ.biUnion (fun i => projectedPieceTiles n a b (.inr (J' i))) =
      (Finset.univ.biUnion (fun i => projectedPieceTiles n a b (.inr (J i)))).map e.toEmbedding := by
    apply Finset.ext
    intro q
    obtain ⟨p, rfl⟩ := e.surjective q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
  have hUnion : (⋃ i, projectedTube n a b (translatedEdge d '' surfacePlaquetteImage (auxiliaryReference S))
      (J' i) R) = e '' ⋃ i, projectedTube n a b (surfacePlaquetteImage (auxiliaryReference S)) (J i) R := by
    simp only [J', d, translatedTube, Set.image_iUnion, e]
  rw [hUnion, rem]
  change _ ∪ (↑((W.map e.toEmbedding) \ (Finset.univ.biUnion
      (fun i => projectedPieceTiles n a b (.inr (J i)))).map e.toEmbedding : Finset (PeriodicTile n a b)) : Set (PeriodicTile n a b)) = _
  rw [← Finset.map_sdiff, Finset.coe_map]
  rfl

/-- The finite tile image of a translated row is the translated quotient tile image. -/
theorem auxiliaryLiftFirst_projectedRowTiles_translate (t : HexCoord) (J : StraightRow) :
    (translatedRow (sortingTranslation t) J).tiles.image (projectPeriodicTile n a b) =
      canonicalPatternTranslation t (J.tiles.image (projectPeriodicTile n a b)) := by
  let d := sortingTranslation t
  let e := canonicalTileTranslation n a b t
  change (translatedRow d J).tiles.image (projectPeriodicTile n a b) =
    (J.tiles.image (projectPeriodicTile n a b)).map e.toEmbedding
  have ht : (translatedRow d J).tiles = J.tiles.map (edgeTranslationEquiv d).toEmbedding :=
    translatedRow_tiles _ _
  rw [ht, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
  apply congrArg (fun f : (HexVertex × HexVertex) → PeriodicTile n a b => J.tiles.image f)
  funext q
  exact physicalProjection_translate t q

/-- The quotient images of the complete retained rows determine the translated
enlargement, even when different row lifts are used on the two references. -/
theorem auxiliaryLiftFirst_torusStackEnlargement_translate_of_rowTiles
    (hn : 3 ≤ (n : ℕ)) (t : HexCoord) (M : HoneycombTorusMatching Λ)
    {I : Type} [Fintype I] {B : Type} [Fintype B] (E : I ≃ B)
    (W : Finset (PeriodicTile n a b)) (J : I → StraightRow) (K : B → StraightRow)
    (L R : ℝ) (hJ : ∀ i, L ≤ (J i).length) (hK : ∀ k, L ≤ (K k).length) :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching t M)
    let φ := surfacePlaquetteImage (auxiliaryReference S)
    let ψ := surfacePlaquetteImage (auxiliaryReference S')
    (∀ i, ((J i).tiles : Set _) ⊆ φ) →
    (∀ k, ((K k).tiles : Set _) ⊆ ψ) →
    (∀ i, (K (E i)).tiles.image (projectPeriodicTile n a b) =
      canonicalPatternTranslation t ((J i).tiles.image (projectPeriodicTile n a b))) →
    periodicStackEnlargement n a b ψ (canonicalPatternTranslation t W) (fun k => .inr (K k)) L R =
      canonicalTileTranslation n a b t '' periodicStackEnlargement n a b φ W (fun i => .inr (J i)) L R := by
  intro S S' φ ψ hJφ hKψ hTiles
  let d := sortingTranslation t
  let J' (k : B) := translatedRow d (J (E.symm k))
  have hJ' (k : B) : L ≤ (J' k).length := hJ (E.symm k)
  have hψ : ψ = translatedEdge d '' φ := by
    obtain ⟨v, hv, href, _⟩ := auxiliaryLiftFirst_torusReference_translate hn t M
    let u := -v
    have hu : diagProj u = d := by
      have h := congrArg Neg.neg hv
      simpa [u, d, diagProj, sub_eq_add_neg, add_comm] using h
    have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' := by
      funext c
      simpa [u, physicalInterfaceCubeTranslate] using (href c).symm
    change surfacePlaquetteImage (auxiliaryReference S') = translatedEdge d '' surfacePlaquetteImage (auxiliaryReference S)
    rw [← hσ, surfaceTiles_translate, hu]
  have hJ'ψ (k : B) : ((J' k).tiles : Set _) ⊆ ψ := by
    rw [hψ]
    intro p hp
    have ht : (J' k).tiles = (J (E.symm k)).tiles.map (edgeTranslationEquiv d).toEmbedding :=
      translatedRow_tiles _ _
    change p ∈ (J' k).tiles at hp
    rw [ht] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q, hJφ _ hq, rfl⟩
  have hpieces (k : B) : (K k).tiles.image (projectPeriodicTile n a b) =
      (J' k).tiles.image (projectPeriodicTile n a b) :=
    (show _ = _ from by simpa only [Equiv.apply_symm_apply] using hTiles (E.symm k)).trans
      (auxiliaryLiftFirst_projectedRowTiles_translate t (J (E.symm k))).symm
  have hTubes (k : B) : projectedTube n a b ψ (K k) R = projectedTube n a b ψ (J' k) R := by
    apply auxiliaryReference_projectedTube_eq_of_tileImage_eq S' (K k) (J' k) R (hKψ k) (hJ'ψ k)
    have eq (A : StraightRow) (d₀ d₁ : DecidableEq (PeriodicTile n a b)) :
        @Finset.image _ _ d₀ (projectPeriodicTile n a b) A.tiles =
          @Finset.image _ _ d₁ (projectPeriodicTile n a b) A.tiles := by
      rw [Subsingleton.elim d₀ d₁]
    exact (eq (K k) _ _).trans ((hpieces k).trans (eq (J' k) _ _))
  have hr : periodicStackEnlargement n a b ψ (canonicalPatternTranslation t W) (fun k => .inr (K k)) L R =
      periodicStackEnlargement n a b ψ (canonicalPatternTranslation t W) (fun k => .inr (J' k)) L R := by
    rw [allLongRows_read _ _ _ _ _ hK, allLongRows_read _ _ _ _ _ hJ']
    have hp (k : B) : projectedPieceTiles n a b (.inr (K k)) = projectedPieceTiles n a b (.inr (J' k)) := by
      simpa only [projectedPieceTiles] using hpieces k
    simp only [hTubes, hp]
  rw [hr]
  have he := liftFirstStackEnlargement_reindex ψ (canonicalPatternTranslation t W) E
    (fun i => translatedRow d (J i)) L R (fun i => hJ i)
  exact he.symm.trans (auxiliaryLiftFirst_torusStackEnlargement_translate hn t M W J L R hJ)

end
end TiltedIsing.Impl.RG
