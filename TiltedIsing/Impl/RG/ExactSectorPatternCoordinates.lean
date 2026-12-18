-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ExactSectorSignedCoordinates
public import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Canonical patterns in finite bipartite coordinates

Coordinate transport of the actual torus partial matchings and their
triangle supports (§4.1.1 [`sec:canonical-extension`]; eq. (4.8) [`eq:signed-canonical-sum`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
noncomputable section
open scoped Classical
local instance patternCoordinateSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance patternCoordinateTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Convert a coordinate edge to its original black-triangle and
orientation code, §4.1.1 [`sec:canonical-extension`]. Only graph edges are used. -/
def exactSectorPairTile (n Θ₁ Θ₂ : ℕ+)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) : PeriodicTile n Θ₁ Θ₂ :=
  ((exactSectorCoordinateIndex n Θ₁ Θ₂ p.1,true),exactSectorPairOrientation n Θ₁ Θ₂ p)

/-- Coordinate endpoints of an original black-anchored tile,
§4.1 [`sec:history-image-law`]. -/
def exactSectorTilePair (n Θ₁ Θ₂ : ℕ+) (t : PeriodicTile n Θ₁ Θ₂) :=
  exactSectorEdgePair n Θ₁ Θ₂ ((exactSectorCoordinateIndex n Θ₁ Θ₂).symm t.1.1) t.2

/-- Coordinate transport is inverse on every graph edge. -/
theorem exactSectorTilePair_pairTile (n Θ₁ Θ₂ : ℕ+)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)))
    (hp : p ∈ (exactSectorBipartiteGraph n Θ₁ Θ₂).edges) :
    exactSectorTilePair n Θ₁ Θ₂ (exactSectorPairTile n Θ₁ Θ₂ p) = p := by
  simpa only [exactSectorTilePair,exactSectorPairTile,Equiv.symm_apply_apply]
    using exactSectorPairOrientation_spec n Θ₁ Θ₂ p hp

/-- Coordinate transport is inverse on every black-anchored original tile. -/
theorem exactSectorPairTile_tilePair (n Θ₁ Θ₂ : ℕ+)
    (t : PeriodicTile n Θ₁ Θ₂) (ht : t.1.2 = true) :
    exactSectorPairTile n Θ₁ Θ₂ (exactSectorTilePair n Θ₁ Θ₂ t) = t := by
  apply Prod.ext
  · apply Prod.ext
    · simp [exactSectorPairTile,exactSectorTilePair,exactSectorEdgePair]
    · exact ht.symm
  · exact exactSectorPairOrientation_edge n Θ₁ Θ₂ _ _

/-- Distinct coordinate graph edges remain distinct original tiles. -/
theorem exactSectorPairTile_injOn (n Θ₁ Θ₂ : ℕ+) :
    Set.InjOn (exactSectorPairTile n Θ₁ Θ₂)
      ((exactSectorBipartiteGraph n Θ₁ Θ₂).edges : Set _) := by
  intro p hp q hq h
  rw [← exactSectorTilePair_pairTile n Θ₁ Θ₂ p hp,
    ← exactSectorTilePair_pairTile n Θ₁ Θ₂ q hq,h]

/-- Original torus tile set corresponding to a coordinate partial matching. -/
def exactSectorPatternTiles (n Θ₁ Θ₂ : ℕ+)
    (P : Finset (Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)))) :
    Finset (PeriodicTile n Θ₁ Θ₂) := P.image (exactSectorPairTile n Θ₁ Θ₂)

/-- A coordinate edge used by a matching becomes exactly that matching's tile. -/
theorem exactSectorPairTile_matchingEdge (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) :
    exactSectorPairTile n Θ₁ Θ₂
      (b,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 b) =
      ((exactSectorCoordinateIndex n Θ₁ Θ₂ b,true),
        M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true)) := by
  exact Prod.ext rfl (exactSectorMatching_orientation n Θ₁ Θ₂ M b)

/-- A coordinate partial matching contained in `M` gives a genuine
subpattern of the matching, not an unrelated pattern carrier. -/
theorem exactSectorPatternTiles_subset_matching (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))
    (hP : PatternContainedInMatching P (exactSectorMatchingToBipartite n Θ₁ Θ₂ M)) :
    exactSectorPatternTiles n Θ₁ Θ₂ P.1 ⊆ canonicalMatchingTiles M := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
  have he : p = (p.1,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 p.1) :=
    Prod.ext rfl (hP p hp).symm
  rw [he,exactSectorPairTile_matchingEdge]
  apply Finset.mem_image.mpr
  exact ⟨(exactSectorCoordinateIndex n Θ₁ Θ₂ p.1,true),by simp,rfl⟩

/-- Every original matching tile maps to the edge selected by its
coordinate permutation. -/
theorem exactSectorTilePair_matching (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (t : PeriodicTile n Θ₁ Θ₂) (ht : t ∈ canonicalMatchingTiles M) :
    exactSectorTilePair n Θ₁ Θ₂ t =
      ((exactSectorCoordinateIndex n Θ₁ Θ₂).symm t.1.1,
        (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1
          ((exactSectorCoordinateIndex n Θ₁ Θ₂).symm t.1.1)) := by
  obtain ⟨hb,hr⟩ := canonicalMatchingTiles_spec M t ht
  have he : t.1 = (t.1.1,true) := Prod.ext rfl hb
  apply Prod.ext
  · rfl
  · dsimp only [exactSectorTilePair,exactSectorEdgePair]
    rw [Equiv.apply_symm_apply,hr,he,← M.orientation_spec,
      exactSectorMatchingToBipartite_apply,Equiv.apply_symm_apply]

/-- Pull a nonempty original subpattern of a matching back to the
finite pattern-algebra carrier, with its partial matching proof derived. -/
def exactSectorPatternFromTiles (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hP : P ⊆ canonicalMatchingTiles M) :
    BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂) := by
  let Q := P.image (exactSectorTilePair n Θ₁ Θ₂)
  have hm (p) (hp : p ∈ Q) :
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 p.1 = p.2 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    rw [exactSectorTilePair_matching n Θ₁ Θ₂ M t (hP ht)]
  refine ⟨Q,hne.image _,?_,?_,?_⟩
  · intro p hp
    have hp' : p = (p.1,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 p.1) :=
      Prod.ext rfl (hm p hp).symm
    rw [hp']
    exact (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).2 p.1
  · intro p hp q hq hpq
    exact Prod.ext hpq ((hm p hp).symm.trans ((congrArg
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 hpq).trans (hm q hq)))
  · intro p hp q hq hpq
    have hb := (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1.injective
      ((hm p hp).trans (hpq.trans (hm q hq).symm))
    exact Prod.ext hb hpq

/-- The pulled-back pattern is contained in the same matching. -/
theorem exactSectorPatternFromTiles_contained (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hP : P ⊆ canonicalMatchingTiles M) :
    PatternContainedInMatching (exactSectorPatternFromTiles n Θ₁ Θ₂ M P hne hP)
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  rw [exactSectorTilePair_matching n Θ₁ Θ₂ M t (hP ht)]

/-- Transporting a genuine original subpattern to coordinates and back
recovers exactly its tile set. -/
theorem exactSectorPatternFromTiles_image (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hP : P ⊆ canonicalMatchingTiles M) :
    exactSectorPatternTiles n Θ₁ Θ₂
      (exactSectorPatternFromTiles n Θ₁ Θ₂ M P hne hP).1 = P := by
  ext t
  simp only [exactSectorPatternTiles,exactSectorPatternFromTiles,Finset.mem_image]
  constructor
  · rintro ⟨p,⟨s,hs,rfl⟩,ht⟩
    rw [exactSectorPairTile_tilePair n Θ₁ Θ₂ s
      (canonicalMatchingTiles_spec M s (hP hs)).1] at ht
    exact ht ▸ hs
  · intro ht
    exact ⟨exactSectorTilePair n Θ₁ Θ₂ t,⟨t,ht,rfl⟩,
      exactSectorPairTile_tilePair n Θ₁ Θ₂ t
        (canonicalMatchingTiles_spec M t (hP ht)).1⟩

/-- Coordinate pattern transport is injective; it retains every edge. -/
theorem exactSectorPatternTiles_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (fun P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂) =>
      exactSectorPatternTiles n Θ₁ Θ₂ P.1) := by
  intro P Q h
  dsimp only at h
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · intro p hp
    have hi : exactSectorPairTile n Θ₁ Θ₂ p ∈ exactSectorPatternTiles n Θ₁ Θ₂ Q.1 :=
      by rw [← h]; exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hi
    exact (exactSectorPairTile_injOn n Θ₁ Θ₂ (Q.2.2.1 hq) (P.2.2.1 hp) he) ▸ hq
  · intro q hq
    have hi : exactSectorPairTile n Θ₁ Θ₂ q ∈ exactSectorPatternTiles n Θ₁ Θ₂ P.1 :=
      by rw [h]; exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hi
    exact (exactSectorPairTile_injOn n Θ₁ Θ₂ (P.2.2.1 hp) (Q.2.2.1 hq) he) ▸ hp

/-- Inside a fixed matching, disjoint coordinate supports are equivalent
to disjoint edge sets. The matching permutation controls white endpoints. -/
theorem exactSectorCoordinateDisjoint_iff {N : ℕ} {G : FiniteBipartiteGraph N}
    (M : BipartitePerfectMatching G) (P Q : BipartitePattern G)
    (hP : PatternContainedInMatching P M) (hQ : PatternContainedInMatching Q M) :
    BipartitePatternsVertexDisjoint P Q ↔ Disjoint P.1 Q.1 := by
  rw [bipartitePatterns_disjoint_iff_black P Q M.1 hP hQ]
  constructor
  · intro hd
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hd (by simp only [List.mem_map]; exact ⟨p,Finset.mem_toList.mpr hp,rfl⟩)
      (by simp only [List.mem_map]; exact ⟨p,Finset.mem_toList.mpr hq,rfl⟩)
  · intro hd b hb hq
    obtain ⟨p,hp,hpb⟩ := List.mem_map.mp hb
    obtain ⟨q,hq,hqb⟩ := List.mem_map.mp hq
    have hpq : p = q := Prod.ext (hpb.trans hqb.symm)
      ((hP p (Finset.mem_toList.mp hp)).symm.trans
        ((congrArg M.1 (hpb.trans hqb.symm)).trans (hQ q (Finset.mem_toList.mp hq))))
    exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp hp)
      (hpq.symm ▸ Finset.mem_toList.mp hq)

/-- Coordinate transport preserves the source's triangle-disjointness
test for subpatterns of a matching, §4.1.1 [`sec:canonical-extension`]. -/
theorem exactSectorPatternTiles_disjoint (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P Q : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))
    (hP : PatternContainedInMatching P (exactSectorMatchingToBipartite n Θ₁ Θ₂ M))
    (hQ : PatternContainedInMatching Q (exactSectorMatchingToBipartite n Θ₁ Θ₂ M)) :
    BipartitePatternsVertexDisjoint P Q ↔
      Disjoint (periodicPatternSupport n Θ₁ Θ₂ (exactSectorPatternTiles n Θ₁ Θ₂ P.1))
        (periodicPatternSupport n Θ₁ Θ₂ (exactSectorPatternTiles n Θ₁ Θ₂ Q.1)) := by
  rw [canonicalMatchingTiles_supportDisjoint_iff M _ _
      (exactSectorPatternTiles_subset_matching n Θ₁ Θ₂ M P hP)
      (exactSectorPatternTiles_subset_matching n Θ₁ Θ₂ M Q hQ),
    exactSectorCoordinateDisjoint_iff _ P Q hP hQ]
  constructor
  · intro hd
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp ht'
    have hpq := exactSectorPairTile_injOn n Θ₁ Θ₂ (Q.2.2.1 hq) (P.2.2.1 hp) he
    exact Finset.disjoint_left.mp hd hp (hpq ▸ hq)
  · intro hd
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
      (Finset.mem_image.mpr ⟨p,hq,rfl⟩)

end
end TiltedIsing.Impl.RG
