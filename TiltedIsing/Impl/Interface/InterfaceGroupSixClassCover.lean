-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassTiles
public import TiltedIsing.Impl.Sos.ConditionalLocalityMetric

/-! # Elementary tile geometry for the marked union of the connecting-union estimate

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The marked union of the groups and marks of the two copies is a
set of triangles of the diagonal torus; the six-class verification of `prop:sos-conditional-locality`
is applied to the set of reference tiles meeting it.  This file collects the elementary facts used for
that passage: every quotient triangle lies in a tile of a perfect matching, tile sets of disjoint face
sets are disjoint, the covered flat diameter is monotone on connected triangle sets, and the support of
a set of tiles each meeting a connected triangle set is connected when it contains that set.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance groupCoverTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance groupCoverVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- Every quotient triangle is an endpoint of the tile edge of a tile of a perfect honeycomb matching
(the matching is perfect: each plane triangle lies in exactly one edge). -/
theorem exists_tile_of_perfectMatching (n Θ₁ Θ₂ : ℕ+) {ψ : Set (HexVertex × HexVertex)}
    (hψ : IsPerfectHoneycombMatching ψ) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    ∃ t ∈ projectPeriodicTile n Θ₁ Θ₂ '' ψ, v ∈ periodicTileEdge n Θ₁ Θ₂ t := by
  obtain ⟨u, rfl⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
  obtain ⟨e, ⟨he, hue⟩, -⟩ := hψ.2 u
  refine ⟨projectPeriodicTile n Θ₁ Θ₂ e, ⟨e, he, rfl⟩, ?_⟩
  rw [periodicTileEdge_project n Θ₁ Θ₂ e (hψ.1 e he)]
  rcases hue with rfl | rfl <;> simp [Sym2.mem_iff]

section Tiles

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Tile sets of disjoint face sets are disjoint (the tile of a reference face determines the face). -/
theorem faceSetTiles_disjoint {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)} (h : Disjoint P Q) :
    Disjoint (faceSetTiles φ hφ P) (faceSetTiles φ hφ Q) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp ht
  obtain ⟨s', hs', h'⟩ := mem_faceSetTiles.mp ht'
  have hss : s' = s := sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ) h'
  subst hss
  exact Finset.disjoint_left.mp h hs hs'

/-- Membership in the decoded pattern of a tile set (independent of the decidability instance). -/
theorem mem_periodicTilePattern_iff {T : Finset (PeriodicTile n Θ₁ Θ₂)}
    {e : Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))} :
    e ∈ periodicTilePattern n Θ₁ Θ₂ T ↔ ∃ t ∈ T, periodicTileEdge n Θ₁ Θ₂ t = e := by
  unfold periodicTilePattern
  simp only [Finset.mem_image]

/-- The first vertex of a tile edge lies on it. -/
theorem fst_mem_periodicTileEdge (t : PeriodicTile n Θ₁ Θ₂) :
    t.1 ∈ periodicTileEdge n Θ₁ Θ₂ t := by
  simp [periodicTileEdge]

/-- The first vertex of a tile belongs to the triangle support of any pattern containing it. -/
theorem fst_mem_periodicPatternSupport {T : Finset (PeriodicTile n Θ₁ Θ₂)}
    {t : PeriodicTile n Θ₁ Θ₂} (ht : t ∈ T) : t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ T :=
  mem_periodicPatternSupport_iff.mpr ⟨t, ht, fst_mem_periodicTileEdge t⟩

/-- The covered flat diameter is monotone in the triangle set, provided the larger set is connected
(so that the covered region is bounded). -/
theorem periodicCoveredDiameter_mono {V V' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    (h : V ⊆ V') (hV' : ((honeycombTorus n Θ₁ Θ₂).induce (V' : Set _)).Connected) :
    periodicCoveredDiameter n Θ₁ Θ₂ V ≤ periodicCoveredDiameter n Θ₁ Θ₂ V' := by
  unfold periodicCoveredDiameter
  apply Metric.diam_mono
  · apply Set.image_mono
    intro x hx
    unfold periodicCoveredSupportRegion at hx ⊢
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨u, hu, hx⟩ := hx
    exact ⟨u, h hu, hx⟩
  · rw [Metric.isBounded_iff]
    refine ⟨V'.card + 3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact quotientAnchorRegion_pair_dist_le V' hV'
      (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ V' hx)
      (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ V' hy)

/-- A connected triangle set `Un` contained in the support of a set `Wt` of tiles each of which
meets `Un` has connected support: the two vertices of a tile are adjacent. -/
theorem periodicPatternSupport_connected_of_meets {Un : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    (hUn : ((honeycombTorus n Θ₁ Θ₂).induce (Un : Set _)).Connected)
    {Wt : Finset (PeriodicTile n Θ₁ Θ₂)} (hsub : Un ⊆ periodicPatternSupport n Θ₁ Θ₂ Wt)
    (hmeet : ∀ t ∈ Wt, ∃ v ∈ Un, v ∈ periodicTileEdge n Θ₁ Θ₂ t) :
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ Wt : Set _)).Connected := by
  obtain ⟨u⟩ := hUn.nonempty
  apply SimpleGraph.induce_connected_of_patches u.1 (hsub u.2)
  intro w hw
  have hw' : w ∈ periodicPatternSupport n Θ₁ Θ₂ Wt := hw
  by_cases hwU : w ∈ Un
  · exact ⟨(Un : Set _), fun v hv => hsub hv, u.2, hwU, hUn.preconnected u ⟨w, hwU⟩⟩
  · obtain ⟨t, ht, hwt⟩ := mem_periodicPatternSupport_iff.mp hw'
    obtain ⟨v, hvU, hvt⟩ := hmeet t ht
    have hvw : (honeycombTorus n Θ₁ Θ₂).Adj v w := by
      have hv' : v = t.1 ∨ v = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 := by
        simpa [periodicTileEdge, Sym2.mem_iff] using hvt
      have hw'' : w = t.1 ∨ w = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 := by
        simpa [periodicTileEdge, Sym2.mem_iff] using hwt
      have hne : v ≠ w := fun h => hwU (h ▸ hvU)
      have hadj : (honeycombTorus n Θ₁ Θ₂).Adj t.1
          (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) := ⟨t.2, rfl⟩
      rcases hv' with h1 | h1 <;> rcases hw'' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hadj
      · rw [h1, h2]; exact hadj.symm
      · exact absurd (h1.trans h2.symm) hne
    refine ⟨insert w (Un : Set _), ?_, Set.mem_insert_of_mem _ u.2, Set.mem_insert _ _, ?_⟩
    · intro z hz
      rcases hz with rfl | hz
      · exact hw
      · exact hsub hz
    · have h1 : ((honeycombTorus n Θ₁ Θ₂).induce (insert w (Un : Set _))).Reachable
          ⟨u.1, Set.mem_insert_of_mem _ u.2⟩ ⟨v, Set.mem_insert_of_mem _ hvU⟩ :=
        (hUn.preconnected u ⟨v, hvU⟩).map (SimpleGraph.induceHomOfLE _ (Set.subset_insert w _)).toHom
      have h2 : ((honeycombTorus n Θ₁ Θ₂).induce (insert w (Un : Set _))).Adj
          ⟨v, Set.mem_insert_of_mem _ hvU⟩ ⟨w, Set.mem_insert _ _⟩ := hvw
      exact h1.trans h2.reachable

end Tiles

end
end TiltedIsing.Impl.Interface
