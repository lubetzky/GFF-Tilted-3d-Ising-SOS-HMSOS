-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstChosenCoefficient
public import TiltedIsing.Impl.RG.HmsosRgCovariance
public import TiltedIsing.Impl.RG.CanonicalTranslationGeometry
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Translation of matchings on the lift-first torus carrier -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge Set
open scoped Classical
noncomputable section

variable {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b
local instance translateTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance translateVertexFintype (n a b : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _

/-- The quotient translation is invertible on the triangle carrier. -/
def auxiliaryLiftFirstTorusVertexTranslation (t : HexCoord) : QuotientHexVertex Λ ≃ QuotientHexVertex Λ where
  toFun := canonicalVertexTranslation n a b t
  invFun v := (v.1 - QuotientAddGroup.mk (sortingTranslation t), v.2)
  left_inv v := by simp [canonicalVertexTranslation]
  right_inv v := by simp [canonicalVertexTranslation]

private theorem translateVertex_neighbor (t : HexCoord) (v : QuotientHexVertex Λ) (i : Fin 3) :
    auxiliaryLiftFirstTorusVertexTranslation t (quotientNeighbor Λ v i) = quotientNeighbor Λ (auxiliaryLiftFirstTorusVertexTranslation t v) i := by
  cases hv : v.2 <;> simp [auxiliaryLiftFirstTorusVertexTranslation,
    canonicalVertexTranslation, quotientNeighbor, add_right_comm, hv]

/-- Conjugation by the existing quotient translation moves every mate. -/
def auxiliaryLiftFirstTranslateTorusMatching (t : HexCoord) (M : HoneycombTorusMatching Λ) :
    HoneycombTorusMatching Λ where
  mate := fun v => auxiliaryLiftFirstTorusVertexTranslation t (M.mate ((auxiliaryLiftFirstTorusVertexTranslation t).symm v))
  adjacent := by
    intro v
    refine ⟨M.orientation ((auxiliaryLiftFirstTorusVertexTranslation t).symm v), ?_⟩
    rw [M.orientation_spec, translateVertex_neighbor, Equiv.apply_symm_apply]
  involutive := by
    intro v
    dsimp only
    rw [Equiv.symm_apply_apply, M.involutive, Equiv.apply_symm_apply]

/-- A translated mate carries exactly the original orientation index. -/
theorem auxiliaryLiftFirstTranslateTorusMatching_orientation (hn : 3 ≤ (n : ℕ))
    (t : HexCoord) (M : HoneycombTorusMatching Λ) (v : QuotientHexVertex Λ) :
    (auxiliaryLiftFirstTranslateTorusMatching t M).orientation
      (auxiliaryLiftFirstTorusVertexTranslation t v) = M.orientation v := by
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  let N := auxiliaryLiftFirstTranslateTorusMatching t M
  apply quotientNeighbor_injective n a b hn
  change quotientNeighbor Λ (e v) (N.orientation (e v)) = _
  rw [← N.orientation_spec]
  change e (M.mate (e.symm (e v))) = quotientNeighbor Λ (e v) (M.orientation v)
  rw [Equiv.symm_apply_apply, M.orientation_spec, translateVertex_neighbor]

/-- The translated matching contains exactly the translated tile codes. -/
theorem auxiliaryLiftFirst_matchingTiles_translate (hn : 3 ≤ (n : ℕ))
    (t : HexCoord) (M : HoneycombTorusMatching Λ) :
    canonicalMatchingTiles (auxiliaryLiftFirstTranslateTorusMatching t M) =
      canonicalPatternTranslation t (canonicalMatchingTiles M) := by
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  let N := auxiliaryLiftFirstTranslateTorusMatching t M
  have read (p : PeriodicTile n a b) (B : HoneycombTorusMatching Λ) :
      p ∈ canonicalMatchingTiles B ↔ p.1.2 = true ∧ p.2 = B.orientation p.1 := by
    refine ⟨canonicalMatchingTiles_spec B p, ?_⟩
    rintro ⟨hb, ho⟩
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
      Prod.ext rfl ho.symm⟩
  ext p
  obtain ⟨q, rfl⟩ := (canonicalTileTranslation n a b t).surjective p
  change (canonicalTileTranslation n a b t) q ∈ canonicalMatchingTiles N ↔
    (canonicalTileTranslation n a b t) q ∈ (canonicalMatchingTiles M).map
      (canonicalTileTranslation n a b t).toEmbedding
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, read, read]
  change q.1.2 = true ∧ q.2 = N.orientation (e q.1) ↔ q.1.2 = true ∧ q.2 = M.orientation q.1
  rw [auxiliaryLiftFirstTranslateTorusMatching_orientation hn t M]

/-- Exact equivalence of torus extendability under translation, using the
actual matching carriers in both directions. -/
theorem auxiliaryLiftFirst_torusExtendable_translate_iff (hn : 3 ≤ (n : ℕ))
    (t : HexCoord) (P : Finset (PeriodicTile n a b)) :
    (∃ M : HoneycombTorusMatching Λ, canonicalPatternTranslation t P ⊆ canonicalMatchingTiles M) ↔
      ∃ M : HoneycombTorusMatching Λ, P ⊆ canonicalMatchingTiles M := by
  have step (R : Finset (PeriodicTile n a b)) (s : HexCoord)
      (M : HoneycombTorusMatching Λ) (h : R ⊆ canonicalMatchingTiles M) :
      canonicalPatternTranslation s R ⊆
        canonicalMatchingTiles (auxiliaryLiftFirstTranslateTorusMatching s M) := by
    rw [auxiliaryLiftFirst_matchingTiles_translate hn]
    exact Finset.map_subset_map.mpr h
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨auxiliaryLiftFirstTranslateTorusMatching (-t) M, ?_⟩
    rw [← canonicalPatternTranslation_inverse t P]
    exact step _ _ M hM
  · rintro ⟨M, hM⟩
    exact ⟨auxiliaryLiftFirstTranslateTorusMatching t M, step P t M hM⟩

end
end TiltedIsing.Impl.RG
