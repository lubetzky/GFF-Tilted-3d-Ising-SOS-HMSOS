-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-!
# Closed covered regions on the periodic honeycomb

The region in §3.1.2 [`sec:fattening`]; Proposition 3.10 [`prop:periodic-witness`] uses every lift of each
quotient triangle. Translating an elementary triangle translates its
whole closed region. Thus the region is independent of representatives
and its connectedness follows from actual honeycomb adjacency.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set SimpleGraph

noncomputable section

/-- Adding a physical diagonal period leaves the quotient point fixed. -/
theorem flatTorusProjection_add_period (n Θ₁ Θ₂ : ℕ+) {t : HexCoord}
    (ht : t ∈ diagonalLattice n Θ₁ Θ₂) (x : DiagonalPoint) :
    flatTorusProjection n Θ₁ Θ₂ (x + realHex t) = flatTorusProjection n Θ₁ Θ₂ x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hh : realHex t ∈ (diagonalLattice n Θ₁ Θ₂).map realHexHom := ⟨t, ht, rfl⟩
  simpa only [add_sub_cancel_left] using hh

/-- Equal quotient triangles have equal projected closed regions,
including boundary points (§2 [`sec:tetris`]; Proposition 3.10 [`prop:periodic-witness`]). -/
theorem triangleRegion_projection_eq (n Θ₁ Θ₂ : ℕ+) {u v : HexVertex}
    (huv : quotientHex (diagonalLattice n Θ₁ Θ₂) u = quotientHex (diagonalLattice n Θ₁ Θ₂) v) :
    flatTorusProjection n Θ₁ Θ₂ '' triangleRegion u =
      flatTorusProjection n Θ₁ Θ₂ '' triangleRegion v := by
  have hh := (quotientHex_eq_iff _ u v).mp huv
  let t := u.1 - v.1
  have ht : t ∈ diagonalLattice n Θ₁ Θ₂ := hh.1
  have hu : u = translateHex t v := by
    apply Prod.ext
    · change u.1 = v.1 + (u.1 - v.1)
      abel
    · exact hh.2
  rw [hu]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let y := x - realHex t
    have hxy : y + realHex t = x := sub_add_cancel _ _
    have hy : y ∈ triangleRegion v := (mem_triangleRegion_translate t v y).mp (hxy ▸ hx)
    exact ⟨y, hy, by rw [← hxy, flatTorusProjection_add_period n Θ₁ Θ₂ ht y]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + realHex t, (mem_triangleRegion_translate t v x).mpr hx,
      flatTorusProjection_add_period n Θ₁ Θ₂ ht x⟩

/-- Closed geometric region of one elementary quotient triangle. -/
def quotientTriangleRegion (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  flatTorusProjection n Θ₁ Θ₂ '' triangleRegion (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v)

/-- This region agrees with every lifted elementary triangle. -/
theorem quotientTriangleRegion_projection (n Θ₁ Θ₂ : ℕ+) (u : HexVertex) :
    quotientTriangleRegion n Θ₁ Θ₂ (quotientHex (diagonalLattice n Θ₁ Θ₂) u) =
      flatTorusProjection n Θ₁ Θ₂ '' triangleRegion u :=
  triangleRegion_projection_eq n Θ₁ Θ₂ (quotientHexRepresentative_spec _ _)

/-- Every quotient elementary triangle is connected in the torus topology. -/
theorem isConnected_quotientTriangleRegion (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    IsConnected (quotientTriangleRegion n Θ₁ Θ₂ v) := by
  let u := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v
  have hc : IsConnected (triangleRegion u) :=
    (convex_convexHull ℝ _).isConnected ⟨latticePoint u.1, latticePoint_mem_triangleRegion u⟩
  exact hc.image _ continuous_quotient_mk'.continuousOn

/-- Adjacent planar triangles share a point of their common edge. -/
theorem triangleRegion_adj_inter_nonempty {u v : HexVertex} (h : honeycomb.Adj u v) :
    (triangleRegion u ∩ triangleRegion v).Nonempty := by
  rcases u with ⟨p, b⟩
  cases b
  · obtain ⟨o, rfl⟩ := (honeycomb_adj_white_iff p v).mp h
    refine ⟨lozengeCenter (whiteVertex p, blackVertex (honeycombWhiteNeighborCoord p o)), ?_, ?_⟩
    all_goals
      apply (mem_triangleRegion_iff _ _).mpr
      fin_cases o <;>
        simp [lozengeCenter, triangleCenter, latticePoint, blackVertex, whiteVertex,
          honeycombWhiteNeighborCoord, smul_eq_mul] <;>
        (repeat' constructor) <;> norm_num <;> linarith
  · obtain ⟨o, rfl⟩ := (honeycomb_adj_black_iff p v).mp h
    refine ⟨lozengeCenter (blackVertex p, whiteVertex (honeycombNeighborCoord p o)), ?_, ?_⟩
    all_goals
      apply (mem_triangleRegion_iff _ _).mpr
      fin_cases o <;>
        simp [lozengeCenter, triangleCenter, latticePoint, blackVertex, whiteVertex,
          honeycombNeighborCoord, smul_eq_mul] <;>
        (repeat' constructor) <;> norm_num <;> linarith

/-- Adjacent quotient triangles have intersecting geometric regions. -/
theorem quotientTriangleRegion_adj_inter_nonempty (n Θ₁ Θ₂ : ℕ+)
    {v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (h : (honeycombTorus n Θ₁ Θ₂).Adj v w) :
    (quotientTriangleRegion n Θ₁ Θ₂ v ∩ quotientTriangleRegion n Θ₁ Θ₂ w).Nonempty := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := (quotientHoneycomb_adj_iff _ v w).mp h
  obtain ⟨x, hxa, hxb⟩ := triangleRegion_adj_inter_nonempty hab
  rw [quotientTriangleRegion_projection, quotientTriangleRegion_projection]
  exact ⟨flatTorusProjection n Θ₁ Θ₂ x, ⟨x, hxa, rfl⟩, ⟨x, hxb, rfl⟩⟩

/-- The covered region is the finite union of the quotient triangles
in the actual support, with no discarded boundary triangles. -/
theorem periodicCoveredSupportRegion_eq_biUnion (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    periodicCoveredSupportRegion n Θ₁ Θ₂ V = ⋃ v ∈ V, quotientTriangleRegion n Θ₁ Θ₂ v := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) u, hu,
      (quotientTriangleRegion_projection n Θ₁ Θ₂ u).symm ▸ hx⟩
  · rintro hx
    obtain ⟨v, hv, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    apply Set.mem_iUnion₂.mpr
    exact ⟨quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v,
      by simpa only [quotientHexRepresentative_spec] using hv, y, hy, rfl⟩

/-- The literal closed-triangle covered region of a connected support
is connected. This justifies the source's adjacency argument for the
cells meeting W itself (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicCoveredSupportRegion_connected (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Connected) :
    IsConnected (periodicCoveredSupportRegion n Θ₁ Θ₂ V) := by
  let F (v : V) := quotientTriangleRegion n Θ₁ Θ₂ v.val
  letI : Nonempty V := hV.nonempty
  have hF (v : V) : IsConnected (F v) := isConnected_quotientTriangleRegion n Θ₁ Θ₂ _
  have hwalk (v w : V) : Relation.ReflTransGen (fun v w : V => (F v ∩ F w).Nonempty) v w := by
    apply Relation.ReflTransGen.mono ?_ v w
      (((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).reachable_iff_reflTransGen v w |>.mp
        (hV.preconnected v w))
    intro a b hab
    exact quotientTriangleRegion_adj_inter_nonempty n Θ₁ Θ₂ hab
  have hc := IsConnected.iUnion_of_reflTransGen hF hwalk
  rw [periodicCoveredSupportRegion_eq_biUnion]
  have he : (⋃ v : V, F v) = ⋃ v ∈ V, quotientTriangleRegion n Θ₁ Θ₂ v := by
    ext x
    simp only [F, Set.mem_iUnion, Subtype.exists, exists_prop, Finset.mem_coe]
  rwa [he] at hc

end

end TiltedIsing.Impl.Lozenge
