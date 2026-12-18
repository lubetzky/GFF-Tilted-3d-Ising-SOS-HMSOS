-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness

/-!
# Identifying the two periodic tile presentations

The projected finite rows of the proof of Proposition 3.10 [`prop:periodic-witness`] use a black triangle and an
orientation. The enumeration at Lemma 3.9 [`lem:periodic-unions`] uses unordered quotient
lozenges. These maps identify the presentations on the given periodic
tiling, including rows and tubes which cross a period.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

noncomputable section

local instance geometryPeriodicTilesQuotientDecidableEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

local instance geometryPeriodicTilesTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The unordered quotient lozenge represented by a black triangle and
an orientation (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicTileEdge (n Θ₁ Θ₂ : ℕ+) (q : PeriodicTile n Θ₁ Θ₂) :
    Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  s(q.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2)

/-- The orientation of an actual edge recovers its opposite triangle. -/
theorem lozengeNeighbor_edgeOrientation {v w : HexVertex} (h : honeycomb.Adj v w) :
    lozengeNeighbor v (edgeOrientation v w) = w := by
  rcases v with ⟨p, b⟩
  cases b
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff p w).mp h
    change lozengeNeighbor (whiteVertex p)
      (edgeOrientation (whiteVertex p) (blackVertex (honeycombWhiteNeighborCoord p i))) = _
    rw [edgeOrientation_whiteNeighbor]
    rfl
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p w).mp h
    change lozengeNeighbor (blackVertex p)
      (edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i))) = _
    rw [edgeOrientation_blackNeighbor]
    rfl

/-- Decoding a projected edge retains exactly its unordered quotient
endpoints. No injectivity of projection is used. -/
theorem periodicTileEdge_project (n Θ₁ Θ₂ : ℕ+) (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) :
    periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ e) =
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(e.1, e.2) := by
  by_cases hb : e.1.2 = true
  · simp only [periodicTileEdge, projectPeriodicTile, hb, ↓reduceIte,
      quotientNeighbor_mk, lozengeNeighbor_edgeOrientation he]
    rfl
  · have hcolor : e.2.2 = true := by
      rcases he with h | h
      · exact False.elim (hb h.1)
      · exact h.1
    simp only [periodicTileEdge, projectPeriodicTile, hb, Bool.false_eq_true,
      ↓reduceIte, quotientNeighbor_mk]
    rw [edgeOrientation_symm he, lozengeNeighbor_edgeOrientation he.symm]
    exact Sym2.eq_swap

/-- The black endpoint of a projected honeycomb tile is black. -/
theorem projectPeriodicTile_black (n Θ₁ Θ₂ : ℕ+) (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) : (projectPeriodicTile n Θ₁ Θ₂ e).1.2 = true := by
  by_cases hb : e.1.2 = true
  · simp [projectPeriodicTile, hb, quotientHex]
  · have hc : e.2.2 = true := by
      rcases he with h | h
      · exact False.elim (hb h.1)
      · exact h.1
    simp [projectPeriodicTile, hb, quotientHex, hc]

/-- Agreement with the periodic orientation function determines the
mate at both endpoints of a planar tile. -/
theorem periodicMatching_mate_of_edge {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) (hM : M.val e.1 = edgeOrientation e.1 e.2) :
    M.mate e.1 = e.2 ∧ M.val e.2 = edgeOrientation e.1 e.2 := by
  have hm : M.mate e.1 = e.2 := by
    change lozengeNeighbor e.1 (M.val e.1) = e.2
    rw [hM, lozengeNeighbor_edgeOrientation he]
  refine ⟨hm, ?_⟩
  have h := M.property.2 e.1
  change M.val (M.mate e.1) = M.val e.1 at h
  rwa [hm, hM] at h

/-- At the black quotient triangle the projected tile has precisely
the given periodic orientation. -/
theorem projectPeriodicTile_orientation (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    {e : HexVertex × HexVertex} (he : honeycomb.Adj e.1 e.2)
    (hM : M.val e.1 = edgeOrientation e.1 e.2) :
    (projectPeriodicTile n Θ₁ Θ₂ e).2 =
      M.val (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂)
        (projectPeriodicTile n Θ₁ Θ₂ e).1) := by
  let b := if e.1.2 then e.1 else e.2
  have hb : M.val b = edgeOrientation e.1 e.2 := by
    dsimp [b]
    split
    · exact hM
    · exact (periodicMatching_mate_of_edge M he hM).2
  have hr := M.property.1
    (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂)
      (projectPeriodicTile n Θ₁ Θ₂ e).1) b
    (quotientHexRepresentative_spec _ _)
  exact hb.symm.trans hr.symm

/-- The black quotient anchor uniquely determines a tile of the given
periodic tiling. -/
theorem projectedTileBlack_injOn (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) :
    Set.InjOn (fun q : PeriodicTile n Θ₁ Θ₂ => q.1) (projectPeriodicTile n Θ₁ Θ₂ '' φ) := by
  rintro q ⟨e, he, rfl⟩ r ⟨f, hf, rfl⟩ h
  change (projectPeriodicTile n Θ₁ Θ₂ e).1 = (projectPeriodicTile n Θ₁ Θ₂ f).1 at h
  apply Prod.ext h
  rw [projectPeriodicTile_orientation n Θ₁ Θ₂ M (hφ.1 e he) (hM e he),
    projectPeriodicTile_orientation n Θ₁ Θ₂ M (hφ.1 f hf) (hM f hf), h]

/-- On a single periodic tiling, decoding loses no black-triangle /
orientation code, even without a local-injectivity assumption. -/
theorem periodicTileEdge_injOn_projected (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) :
    Set.InjOn (periodicTileEdge n Θ₁ Θ₂) (projectPeriodicTile n Θ₁ Θ₂ '' φ) := by
  rintro q ⟨e, he, rfl⟩ r ⟨f, hf, rfl⟩ h
  have hb := projectPeriodicTile_black n Θ₁ Θ₂ e (hφ.1 e he)
  have hc := projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf)
  have hblack : (projectPeriodicTile n Θ₁ Θ₂ e).1 =
      (projectPeriodicTile n Θ₁ Θ₂ f).1 := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · have hh := congrArg Prod.snd h.1
      simp only [quotientNeighbor, hb, hc, Bool.not_true] at hh
      contradiction
  apply Prod.ext hblack
  rw [projectPeriodicTile_orientation n Θ₁ Θ₂ M (hφ.1 e he) (hM e he),
    projectPeriodicTile_orientation n Θ₁ Θ₂ M (hφ.1 f hf) (hM f hf), hblack]

/-- Decode a finite quotient tile pattern using the existing unordered
lozenge carrier (Lemma 3.9 [`lem:periodic-unions`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicTilePattern (n Θ₁ Θ₂ : ℕ+) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
  classical
  exact T.image (periodicTileEdge n Θ₁ Θ₂)

/-- Decoding preserves unions of finite patterns. -/
theorem periodicTilePattern_union (n Θ₁ Θ₂ : ℕ+)
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicTilePattern n Θ₁ Θ₂ (T ∪ W) =
      periodicTilePattern n Θ₁ Θ₂ T ∪ periodicTilePattern n Θ₁ Θ₂ W := by
  classical
  exact Finset.image_union _ _

/-- Decoding preserves the union of the six classes. -/
theorem periodicTilePattern_biUnion (n Θ₁ Θ₂ : ℕ+)
    (U : Fin 6 → Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion U) =
      Finset.univ.biUnion (fun i => periodicTilePattern n Θ₁ Θ₂ (U i)) := by
  classical
  exact Finset.biUnion_image

/-- Decoding preserves the cardinality of any subpattern of the given
periodic tiling. -/
theorem periodicTilePattern_card (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    (periodicTilePattern n Θ₁ Θ₂ T).card = T.card := by
  classical
  apply Finset.card_image_iff.mpr
  exact (periodicTileEdge_injOn_projected n Θ₁ Θ₂ φ hφ M hM).mono hT

/-- Decoding retains exactly the existing endpoint support used by the
projected-row construction. -/
theorem periodicTilePattern_support (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ T) =
      periodicPatternSupport n Θ₁ Θ₂ T := by
  classical
  ext v
  simp only [TorusPatterns.lozengePatternSupport, periodicTilePattern,
    periodicPatternSupport, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨q, hq, rfl⟩, hv⟩
    exact ⟨q, hq, by simpa [periodicTileEdge] using hv⟩
  · rintro ⟨q, hq, hv⟩
    exact ⟨periodicTileEdge n Θ₁ Θ₂ q, ⟨q, hq, rfl⟩,
      by simpa [periodicTileEdge] using hv⟩

/-- Any finite subpattern of a quotient perfect matching is a lozenge
matching in the existing unordered carrier. -/
theorem quotientMatching_pattern {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (P : Finset (Sym2 (QuotientHexVertex L)))
    (hP : (P : Set _) ⊆ M.subgraph.edgeSet) : TorusPatterns.IsLozengeMatching P := by
  classical
  constructor
  · intro e he
    induction e using Sym2.ind with
    | _ v w => exact M.subgraph.adj_sub (hP he)
  · intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hv)
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hv')
    have he' : M.subgraph.Adj v w := by simpa [hw] using hP he
    have hf' : M.subgraph.Adj v z := by simpa [hz] using hP hf
    have hwz := M.isPerfectMatching.1.eq_of_adj_left he' hf'
    exact hne (by rw [hw, hz, hwz])

/-- Decoding any subset of the given periodic tiling gives an actual
partial matching, with no additional matching premise. -/
theorem periodicTilePattern_matching (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ T) := by
  classical
  apply quotientMatching_pattern M.descend
  rintro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, ha, rfl⟩ := hT hq
  change M.descend.mate (projectPeriodicTile n Θ₁ Θ₂ a).1 =
    quotientNeighbor _ (projectPeriodicTile n Θ₁ Θ₂ a).1
      (projectPeriodicTile n Θ₁ Θ₂ a).2
  change quotientNeighbor _ _ _ = _
  rw [projectPeriodicTile_orientation n Θ₁ Θ₂ M (hφ.1 a ha) (hM a ha)]

/-- Decoded pieces have exactly the quotient triangle support size:
two triangles per lozenge, including period crossings. -/
theorem periodicPatternSupport_card (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    (periodicPatternSupport n Θ₁ Θ₂ T).card = 2 * T.card := by
  rw [← periodicTilePattern_support,
    TorusPatterns.lozengePatternSupport_card _
      (periodicTilePattern_matching n Θ₁ Θ₂ φ hφ M hM T hT),
    periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM T hT]

/-- The region of an unordered quotient pattern is exactly the union
of its closed elementary triangles, using all lifts (§3.1.2 [`sec:fattening`]; Proposition 3.10 [`prop:periodic-witness`]). -/
theorem torusCoveredRegion_eq_supportRegion (n Θ₁ Θ₂ : ℕ+)
    (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hP : ∀ e ∈ P, e ∈ (honeycombTorus n Θ₁ Θ₂).edgeSet) :
    torusCoveredRegion n Θ₁ Θ₂ (P : Set _) =
      periodicCoveredSupportRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport P) := by
  classical
  ext x
  constructor
  · rintro ⟨v, w, hvw, he, z, hz, rfl⟩
    rcases hz with hz | hz
    · apply Set.mem_iUnion₂.mpr
      refine ⟨v, Finset.mem_biUnion.mpr ⟨_, he, ?_⟩, z, hz, rfl⟩
      simp
    · apply Set.mem_iUnion₂.mpr
      refine ⟨w, Finset.mem_biUnion.mpr ⟨_, he, ?_⟩, z, hz, rfl⟩
      simp
  · intro hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hue)
    have he' : s(quotientHex (diagonalLattice n Θ₁ Θ₂) u, w) ∈ P := by
      simpa [hw] using he
    have hadj : (honeycombTorus n Θ₁ Θ₂).Adj
        (quotientHex (diagonalLattice n Θ₁ Θ₂) u) w := by
      simpa [hw] using hP e he
    obtain ⟨o, rfl⟩ := hadj
    rw [quotientNeighbor_mk] at he'
    refine ⟨u, lozengeNeighbor u o, ?_, he', z, Or.inl hz, rfl⟩
    rcases u with ⟨p, b⟩
    cases b
    · exact (honeycomb_adj_white_iff p _).mpr ⟨o, rfl⟩
    · exact (honeycomb_adj_black_iff p _).mpr ⟨o, rfl⟩

/-- The geometric diameter used by the net estimate is therefore the
source diameter of the actual lozenge-covered region. -/
theorem periodicTilePattern_coveredRegion (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ T : Set _) =
      periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) := by
  rw [torusCoveredRegion_eq_supportRegion n Θ₁ Θ₂ _
    (periodicTilePattern_matching n Θ₁ Θ₂ φ hφ M hM T hT).1,
    periodicTilePattern_support]

end

end TiltedIsing.Impl.Lozenge
