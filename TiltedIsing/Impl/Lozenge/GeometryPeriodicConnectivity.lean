-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgets

/-!
# Connectedness of the projected stack witness

The proof of Proposition 3.10 [`prop:periodic-witness`] transfers the construction without assuming a globally
injective lift. Each individual row tube has connected planar triangle
support. Its quotient is connected, meets the original connected pattern,
and is contained in the same deterministic enlargement.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set SimpleGraph

noncomputable section

local instance geometryPeriodicConnectivityQuotientDecidableEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

local instance geometryPeriodicConnectivityTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Projecting an actual planar edge pattern commutes with decoding. -/
theorem periodicTilePattern_project (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (HexVertex × HexVertex)) (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2) :
    periodicTilePattern n Θ₁ Θ₂ (U.image (projectPeriodicTile n Θ₁ Θ₂)) =
      U.image (fun e => Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(e.1, e.2)) := by
  classical
  rw [periodicTilePattern, Finset.image_image]
  apply Finset.image_congr
  intro e he
  exact periodicTileEdge_project n Θ₁ Θ₂ e (hU e he)

/-- The triangle support of a projected planar pattern is exactly the
projection of its triangle support. -/
theorem periodicPatternSupport_project (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (HexVertex × HexVertex)) (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2) :
    periodicPatternSupport n Θ₁ Θ₂ (U.image (projectPeriodicTile n Θ₁ Θ₂)) =
      (triangleSupport U).image (quotientHex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  rw [← periodicTilePattern_support, periodicTilePattern_project n Θ₁ Θ₂ U hU]
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    have hv' : v = quotientHex (diagonalLattice n Θ₁ Θ₂) f.1 ∨
        v = quotientHex (diagonalLattice n Θ₁ Θ₂) f.2 := by
      simpa only [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff] using hv
    rcases hv' with rfl | rfl
    · exact Finset.mem_image.mpr ⟨f.1, (mem_triangleSupport_iff U _).mpr
        ⟨f, hf, Or.inl rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨f.2, (mem_triangleSupport_iff U _).mpr
        ⟨f, hf, Or.inr rfl⟩, rfl⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e, he, hu⟩ := (mem_triangleSupport_iff U u).mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨_, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    rcases hu with rfl | rfl <;> simp

/-- A connected induced honeycomb support stays connected under the
actual translation quotient. -/
theorem quotientHoneycomb_connected_image (L : AddSubgroup HexCoord)
    (V : Finset HexVertex) (hV : (honeycomb.induce (V : Set _)).Connected) :
    ((quotientHoneycomb L).induce ((V.image (quotientHex L)) : Set _)).Connected := by
  classical
  let f : (honeycomb.induce (V : Set _)) →g
      ((quotientHoneycomb L).induce ((V.image (quotientHex L)) : Set _)) :=
    { toFun := fun v => ⟨quotientHex L v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩
      map_rel' := by
        intro v w hvw
        exact (quotientHoneycomb_adj_iff L _ _).mpr ⟨v.val, w.val, rfl, rfl, hvw⟩ }
  obtain ⟨r⟩ := hV.nonempty
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨f r, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact (hV.preconnected r ⟨u, hu⟩).map f

/-- Membership in the source projected triangle support. -/
@[simp] theorem mem_periodicPatternSupport_iff (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ periodicPatternSupport n Θ₁ Θ₂ T ↔
      ∃ q ∈ T, v = q.1 ∨ v = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2 := by
  classical
  simp [periodicPatternSupport]

/-- Support is monotone for the existing projected-tile carrier. -/
theorem periodicPatternSupport_mono (n Θ₁ Θ₂ : ℕ+)
    {T W : Finset (PeriodicTile n Θ₁ Θ₂)} (h : T ⊆ W) :
    periodicPatternSupport n Θ₁ Θ₂ T ⊆ periodicPatternSupport n Θ₁ Θ₂ W := by
  classical
  intro v hv
  simp only [periodicPatternSupport, Finset.mem_biUnion] at hv ⊢
  obtain ⟨q, hq, hvq⟩ := hv
  exact ⟨q, h hq, hvq⟩

/-- A projected straight tube has connected actual triangle support.
The tube itself need not project injectively (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem projectedTube_connected (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (J : StraightRow) (hJ : 0 < J.length) {R : ℝ} (hR : 2 ≤ R) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset : Set _)).Connected := by
  classical
  let U := (straightTube_finite φ hφ J hR).toFinset
  have heq : (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset =
      U.image (projectPeriodicTile n Θ₁ Θ₂) := by
    ext q
    simp [U, projectedTube]
  rw [heq, periodicPatternSupport_project n Θ₁ Θ₂ U (by
    intro e he
    exact hφ.1 e ((Set.Finite.mem_toFinset _).mp he).1)]
  exact quotientHoneycomb_connected_image _ _ (straightTube_connected φ hφ J hJ hR)

/-- Connectedness of the actual deterministic periodic enlargement,
the proof of Proposition 3.10 [`prop:periodic-witness`]. Only the original pattern's connectedness and original
row cover are assumed. -/
theorem periodicStackEnlargement_connected_of_eq {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R)
    (hrows : ∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ T : Set _)).Connected)
    (hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R) :
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ W : Set _)).Connected := by
  classical
  have hTW : T ⊆ W := by
    intro q hq
    rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L hR hrows hq
  have hVTW : (periodicPatternSupport n Θ₁ Θ₂ T : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      periodicPatternSupport n Θ₁ Θ₂ W := by
    intro v hv
    exact periodicPatternSupport_mono n Θ₁ Θ₂ hTW hv
  obtain ⟨root⟩ := hconn.nonempty
  apply (honeycombTorus n Θ₁ Θ₂).induce_connected_of_patches root.val (hVTW root.property)
  intro v hv
  obtain ⟨q, hq, hvq⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ W v).mp hv
  have hqW : q ∈ periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R := by
    rw [← hW]
    exact hq
  rcases hqW with hqU | hq₀
  · obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hqU
    let J := retainedRow pieces L j
    have hJφ : (J.tiles : Set _) ⊆ φ := hrows j.val J (retainedRow_piece pieces L j)
    have hJpos : 0 < J.length := by
      have hh := retainedRow_length pieces L j
      have hp : (0 : ℝ) < J.length := lt_of_lt_of_le hL hh
      exact_mod_cast hp
    let U := (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset
    have hU : (U : Set _) = projectedTube n Θ₁ Θ₂ φ J R := Set.Finite.coe_toFinset _
    have hconnU := projectedTube_connected n Θ₁ Θ₂ φ hφ J hJpos hR
    have hUW : U ⊆ W := by
      intro r hr
      rw [← Finset.mem_coe, hW]
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, by rwa [← hU]⟩)
    have he₀ : J.tile 0 ∈ J.tiles := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hJpos, rfl⟩
    let q₀ := projectPeriodicTile n Θ₁ Θ₂ (J.tile 0)
    have hq₀T : q₀ ∈ T := by
      rw [hcover]
      apply Finset.mem_biUnion.mpr
      refine ⟨j.val, Finset.mem_univ _, ?_⟩
      rw [retainedRow_piece pieces L j]
      exact Finset.mem_image.mpr ⟨_, he₀, rfl⟩
    have hq₀U : q₀ ∈ U := by
      rw [← Finset.mem_coe, hU]
      exact ⟨J.tile 0, J.tiles_subset_straightTube φ hJφ hR he₀, rfl⟩
    have hmeet : ((periodicPatternSupport n Θ₁ Θ₂ T : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
        periodicPatternSupport n Θ₁ Θ₂ U).Nonempty := by
      exact ⟨q₀.1, (mem_periodicPatternSupport_iff n Θ₁ Θ₂ T _).mpr ⟨q₀, hq₀T, Or.inl rfl⟩,
        (mem_periodicPatternSupport_iff n Θ₁ Θ₂ U _).mpr ⟨q₀, hq₀U, Or.inl rfl⟩⟩
    have hc := (honeycombTorus n Θ₁ Θ₂).induce_union_connected
      hconn.preconnected hconnU.preconnected hmeet
    have hsub : (periodicPatternSupport n Θ₁ Θ₂ T : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∪
        periodicPatternSupport n Θ₁ Θ₂ U ⊆ periodicPatternSupport n Θ₁ Θ₂ W := by
      intro w hw
      exact hw.elim (fun h => hVTW h)
        (fun h => periodicPatternSupport_mono n Θ₁ Θ₂ hUW h)
    have hvU : v ∈ periodicPatternSupport n Θ₁ Θ₂ U :=
      (mem_periodicPatternSupport_iff n Θ₁ Θ₂ U _).mpr ⟨q, by rwa [← hU] at hqj, hvq⟩
    exact ⟨_, hsub, Or.inl root.property, Or.inr hvU,
      hc.preconnected ⟨root.val, Or.inl root.property⟩ ⟨v, Or.inr hvU⟩⟩
  · have hqT := (Finset.mem_sdiff.mp hq₀).1
    have hvT : v ∈ periodicPatternSupport n Θ₁ Θ₂ T :=
      (mem_periodicPatternSupport_iff n Θ₁ Θ₂ T _).mpr ⟨q, hqT, hvq⟩
    exact ⟨_, hVTW, root.property, hvT, hconn.preconnected root ⟨v, hvT⟩⟩

end

end TiltedIsing.Impl.Lozenge
