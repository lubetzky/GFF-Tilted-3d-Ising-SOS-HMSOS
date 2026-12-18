-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintCover

/-!
# Connectivity of the planar dot-and-stack cover

Definition 3.1 [`def:footprint`]; §3.1.2 [`sec:fattening`]: complete walls connect the reference dots
of adjacent selected columns. This proves connectivity on the actual
honeycomb triangle support, not merely on the sorting plane.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section

/-- Reachability in the actual projected footprint patch (Definition 3.1 [`def:footprint`]). -/
def PlanarFootprintReach (φ : Cube → Bool) (D : Finset Square) (u v : HexVertex) : Prop :=
  ∃ (hu : u ∈ triangleSupport (footprintStackPattern φ D))
    (hv : v ∈ triangleSupport (footprintStackPattern φ D)),
    (honeycomb.induce (triangleSupport (footprintStackPattern φ D) : Set HexVertex)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩

theorem PlanarFootprintReach.refl {φ : Cube → Bool} {D : Finset Square} {u : HexVertex}
    (hu : u ∈ triangleSupport (footprintStackPattern φ D)) : PlanarFootprintReach φ D u u :=
  ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

theorem PlanarFootprintReach.symm {φ : Cube → Bool} {D : Finset Square} {u v : HexVertex}
    (h : PlanarFootprintReach φ D u v) : PlanarFootprintReach φ D v u := by
  obtain ⟨hu, hv, h⟩ := h
  exact ⟨hv, hu, h.symm⟩

theorem PlanarFootprintReach.trans {φ : Cube → Bool} {D : Finset Square} {u v w : HexVertex}
    (h : PlanarFootprintReach φ D u v) (h' : PlanarFootprintReach φ D v w) :
    PlanarFootprintReach φ D u w := by
  obtain ⟨hu, hv, h⟩ := h
  obtain ⟨_, hw, h'⟩ := h'
  exact ⟨hu, hw, h.trans h'⟩

theorem planarFootprintReach_adj {φ : Cube → Bool} {D : Finset Square} {u v : HexVertex}
    (hu : u ∈ triangleSupport (footprintStackPattern φ D))
    (hv : v ∈ triangleSupport (footprintStackPattern φ D)) (h : honeycomb.Adj u v) :
    PlanarFootprintReach φ D u v := ⟨hu, hv, SimpleGraph.Adj.reachable h⟩

theorem planarFootprint_endpoints (φ : Cube → Bool) (D : Finset Square)
    {a : HexVertex × HexVertex} (ha : a ∈ footprintStackPattern φ D) :
    a.1 ∈ triangleSupport (footprintStackPattern φ D) ∧
      a.2 ∈ triangleSupport (footprintStackPattern φ D) :=
  ⟨(mem_triangleSupport_iff _ _).mpr ⟨a, ha, Or.inl rfl⟩,
    (mem_triangleSupport_iff _ _).mpr ⟨a, ha, Or.inr rfl⟩⟩

/-- Projected reference dot, in the existing plaquette projection. -/
def planarFootprintDot (φ : Cube → Bool) (x : Square) : HexVertex × HexVertex :=
  plaquetteEdge (footprintStackDot φ x).1 (footprintStackDot φ x).2

theorem planarFootprintDot_mem (φ : Cube → Bool) (D : Finset Square) {x : Square}
    (hx : x ∈ footprintStackNeighborhood D) : planarFootprintDot φ x ∈ footprintStackPattern φ D := by
  apply Finset.mem_image.mpr
  exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩

theorem planarFootprintRow_mem (φ : Cube → Bool) (D : Finset Square)
    {e : Square × Fin 2} (he : e ∈ footprintStackEdges D) {k : ℕ}
    (hk : k < (footprintStackRow φ e).length) :
    (footprintStackRow φ e).tile k ∈ footprintStackPattern φ D := by
  rw [footprintStackPieces_cover]
  exact Finset.mem_biUnion.mpr ⟨.inr ⟨e, he⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩

/-- Virtual wall vertex at each integer level, read downwards from the
upper column. For normal zero use black triangles, for normal one white. -/
def planarWallVertex (φ : Cube → Bool) (e : Square × Fin 2) (k : ℕ) : HexVertex :=
  ((e.1.1 - TiltedIsing.columnHeight φ e.1 + k,
    e.1.2 - TiltedIsing.columnHeight φ e.1 + k), decide (e.2 = 0))

theorem planarWallVertex_zero (φ : Cube → Bool) (e : Square × Fin 2) :
    planarWallVertex φ e 0 =
      if e.2 = 0 then (planarFootprintDot φ e.1).1 else (planarFootprintDot φ e.1).2 := by
  rcases e with ⟨x, d⟩
  fin_cases d <;> ext <;>
    simp [planarWallVertex, planarFootprintDot, footprintStackDot, plaquetteEdge,
      blackVertex, whiteVertex, diagProj] <;> ring

theorem planarWallVertex_succ (φ : Cube → Bool) (e : Square × Fin 2) (k : ℕ) :
    planarWallVertex φ e (k + 1) = if e.2 = 0 then ((footprintStackRow φ e).tile k).1
      else ((footprintStackRow φ e).tile k).2 := by
  rw [footprintStackRow_tile]
  rcases e with ⟨x, d⟩
  fin_cases d <;> ext <;>
    simp [planarWallVertex, plaquetteEdge, blackVertex, whiteVertex, diagProj] <;> ring

theorem planarWallVertex_adj (φ : Cube → Bool) (e : Square × Fin 2) (k : ℕ) :
    honeycomb.Adj (planarWallVertex φ e k)
      (if e.2 = 0 then ((footprintStackRow φ e).tile k).2
        else ((footprintStackRow φ e).tile k).1) := by
  rw [footprintStackRow_tile]
  rcases e with ⟨x, d⟩
  fin_cases d
  · apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [planarWallVertex, plaquetteEdge, blackVertex, whiteVertex,
      honeycombNeighborCoord, diagProj] <;> ring
  · apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨0, ?_⟩
    ext <;> simp [planarWallVertex, plaquetteEdge, blackVertex, whiteVertex,
      honeycombWhiteNeighborCoord, diagProj] <;> ring

theorem planarWallVertex_reach (φ : Cube → Bool) (D : Finset Square)
    {e : Square × Fin 2} (he : e ∈ footprintStackEdges D) (k : ℕ)
    (hk : k ≤ (footprintStackRow φ e).length) :
    PlanarFootprintReach φ D (planarWallVertex φ e 0) (planarWallVertex φ e k) := by
  have hx : e.1 ∈ footprintStackNeighborhood D :=
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  induction k with
  | zero =>
    rw [planarWallVertex_zero]
    have hm := planarFootprint_endpoints φ D (planarFootprintDot_mem φ D hx)
    split <;> apply PlanarFootprintReach.refl <;> tauto
  | succ k ih =>
    have hk' : k < (footprintStackRow φ e).length := by omega
    have hr := ih (by omega)
    have hm := planarFootprint_endpoints φ D (planarFootprintRow_mem φ D he hk')
    have htile := (footprintStackRow φ e).tile_adj k
    have hstep : PlanarFootprintReach φ D (planarWallVertex φ e k)
        (planarWallVertex φ e (k + 1)) := by
      have hrCopy := hr
      obtain ⟨_, hstart, _⟩ := hrCopy
      have ha := planarWallVertex_adj φ e k
      rw [planarWallVertex_succ]
      by_cases hd : e.2 = 0
      · simp only [hd, ite_true] at ha ⊢
        exact (planarFootprintReach_adj hstart hm.2 ha).trans
          (planarFootprintReach_adj hm.2 hm.1 htile.1.symm)
      · simp only [hd, ite_false] at ha ⊢
        exact (planarFootprintReach_adj hstart hm.1 ha).trans
          (planarFootprintReach_adj hm.1 hm.2 htile.1)
    exact hr.trans hstep

/-- The last virtual vertex joins the reference dot of the lower column. -/
theorem planarWallVertex_last_adj (φ : Cube → Bool) (hg : IsGraphConfiguration φ)
    (hm : Monotone3 φ) (e : Square × Fin 2) :
    honeycomb.Adj (planarWallVertex φ e (footprintStackRow φ e).length)
      (if e.2 = 0 then (planarFootprintDot φ (footprintStackNeighbor e.1 e.2)).2
        else (planarFootprintDot φ (footprintStackNeighbor e.1 e.2)).1) := by
  have hn : ((footprintStackRow φ e).length : ℤ) = TiltedIsing.columnHeight φ e.1 -
      TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (footprintStack_height_le φ hg hm _ _))
  have hv : planarWallVertex φ e (footprintStackRow φ e).length =
      ((e.1.1 - TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2),
        e.1.2 - TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2)),
        decide (e.2 = 0)) := by
    simp only [planarWallVertex, hn]
    congr 1 <;> ext <;> ring
  rw [hv]
  rcases e with ⟨x, d⟩
  fin_cases d
  · apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [planarFootprintDot, footprintStackDot, footprintStackNeighbor,
      plaquetteEdge, blackVertex, whiteVertex, diagProj, honeycombNeighborCoord] <;> ring
  · apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨0, ?_⟩
    ext <;> simp [planarFootprintDot, footprintStackDot, footprintStackNeighbor,
      plaquetteEdge, blackVertex, whiteVertex, diagProj, honeycombWhiteNeighborCoord] <;> ring

theorem planarFootprint_dots_neighbor (φ : Cube → Bool) (hg : IsGraphConfiguration φ)
    (hm : Monotone3 φ) (D : Finset Square) {e : Square × Fin 2}
    (he : e ∈ footprintStackEdges D) :
    PlanarFootprintReach φ D (planarFootprintDot φ e.1).1
      (planarFootprintDot φ (footprintStackNeighbor e.1 e.2)).1 := by
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hy := (Finset.mem_filter.mp he).2
  have hmx := planarFootprint_endpoints φ D (planarFootprintDot_mem φ D hx)
  have hmy := planarFootprint_endpoints φ D (planarFootprintDot_mem φ D hy)
  have hr := planarWallVertex_reach φ D he (footprintStackRow φ e).length le_rfl
  have hrCopy := hr
  obtain ⟨_, hlast, _⟩ := hrCopy
  have hfirst : PlanarFootprintReach φ D (planarFootprintDot φ e.1).1
      (planarWallVertex φ e 0) := by
    rw [planarWallVertex_zero]
    split
    · exact PlanarFootprintReach.refl hmx.1
    · exact planarFootprintReach_adj hmx.1 hmx.2 (plaquetteEdge_adj _ _)
  apply hfirst.trans (hr.trans ?_)
  have ha := planarWallVertex_last_adj φ hg hm e
  by_cases hd : e.2 = 0
  · rw [if_pos hd] at ha
    exact (planarFootprintReach_adj hlast hmy.2 ha).trans
      (planarFootprintReach_adj hmy.2 hmy.1 (plaquetteEdge_adj _ _).symm)
  · rw [if_neg hd] at ha
    exact planarFootprintReach_adj hlast hmy.1 ha

theorem planarFootprint_dots_adj (φ : Cube → Bool) (hg : IsGraphConfiguration φ)
    (hm : Monotone3 φ) (D : Finset Square) {x y : Square}
    (hx : x ∈ footprintStackNeighborhood D) (hy : y ∈ footprintStackNeighborhood D)
    (hxy : SqAdj x y) :
    PlanarFootprintReach φ D (planarFootprintDot φ x).1 (planarFootprintDot φ y).1 := by
  have hcases : y = footprintStackNeighbor x 0 ∨ y = footprintStackNeighbor x 1 ∨
      x = footprintStackNeighbor y 0 ∨ x = footprintStackNeighbor y 1 := by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    unfold SqAdj at hxy
    simp only [footprintStackNeighbor, Fin.isValue, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  rcases hcases with rfl | rfl | hxy | hxy
  · apply planarFootprint_dots_neighbor φ hg hm D (e := (x, 0))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hy⟩
  · apply planarFootprint_dots_neighbor φ hg hm D (e := (x, 1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hy⟩
  · rw [hxy] at hx ⊢
    apply PlanarFootprintReach.symm
    apply planarFootprint_dots_neighbor φ hg hm D (e := (y, 0))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hx⟩
  · rw [hxy] at hx ⊢
    apply PlanarFootprintReach.symm
    apply planarFootprint_dots_neighbor φ hg hm D (e := (y, 1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hx⟩

theorem planarFootprint_dots_connected (φ : Cube → Bool) (hg : IsGraphConfiguration φ)
    (hm : Monotone3 φ) (D : Finset Square) (hD : SqStarConnected (D : Set Square))
    {x y : Square} (hx : x ∈ footprintStackNeighborhood D)
    (hy : y ∈ footprintStackNeighborhood D) :
    PlanarFootprintReach φ D (planarFootprintDot φ x).1 (planarFootprintDot φ y).1 := by
  have hxc : x ∈ nbhd2 (D : Set Square) := by rwa [← footprintStackNeighborhood_coe]
  have hyc : y ∈ nbhd2 (D : Set Square) := by rwa [← footprintStackNeighborhood_coe]
  have hp := footprintNeighborhood_faceConnected D hD hxc hyc
  induction hp with
  | refl =>
      exact PlanarFootprintReach.refl
        (planarFootprint_endpoints φ D (planarFootprintDot_mem φ D hx)).1
  | @tail u v hp huv ih =>
    have hu : u ∈ footprintStackNeighborhood D := by
      rw [← Finset.mem_coe, footprintStackNeighborhood_coe]; exact huv.1
    have hv : v ∈ footprintStackNeighborhood D := by
      rw [← Finset.mem_coe, footprintStackNeighborhood_coe]; exact huv.2.1
    exact (ih hu huv.1).trans (planarFootprint_dots_adj φ hg hm D hu hv huv.2.2)

theorem planarFootprint_vertex_reaches_dot (φ : Cube → Bool) (D : Finset Square)
    {u : HexVertex} (hu : u ∈ triangleSupport (footprintStackPattern φ D)) :
    ∃ x ∈ footprintStackNeighborhood D,
      PlanarFootprintReach φ D u (planarFootprintDot φ x).1 := by
  obtain ⟨a, ha, hua⟩ := (mem_triangleSupport_iff _ _).mp hu
  rw [footprintStackPieces_cover] at ha
  obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
  rcases i with x | e
  · have heq : a = planarFootprintDot φ x.val := Finset.mem_singleton.mp hai
    subst a
    refine ⟨x.val, x.property, ?_⟩
    rcases hua with rfl | rfl
    · exact PlanarFootprintReach.refl hu
    · have hm := planarFootprint_endpoints φ D (planarFootprintDot_mem φ D x.property)
      exact planarFootprintReach_adj hm.2 hm.1 (plaquetteEdge_adj _ _).symm
  · change a ∈ (footprintStackRow φ e.val).tiles at hai
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hai
    have hk' := Finset.mem_range.mp hk
    have hx := (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1
    refine ⟨e.val.1, hx, ?_⟩
    have hm := planarFootprint_endpoints φ D (planarFootprintRow_mem φ D e.property hk')
    have hdot := planarFootprint_endpoints φ D (planarFootprintDot_mem φ D hx)
    have hr := planarWallVertex_reach φ D e.property (k + 1) (by omega)
    have ht := (footprintStackRow φ e.val).tile_adj k
    have hlink : PlanarFootprintReach φ D u (planarWallVertex φ e.val (k + 1)) := by
      rw [planarWallVertex_succ]
      by_cases hd : e.val.2 = 0
      · simp only [hd, ite_true]
        rcases hua with rfl | rfl
        · exact PlanarFootprintReach.refl hm.1
        · exact planarFootprintReach_adj hm.2 hm.1 ht.1.symm
      · simp only [hd, ite_false]
        rcases hua with rfl | rfl
        · exact planarFootprintReach_adj hm.1 hm.2 ht.1
        · exact PlanarFootprintReach.refl hm.2
    have hend : PlanarFootprintReach φ D (planarWallVertex φ e.val 0)
        (planarFootprintDot φ e.val.1).1 := by
      rw [planarWallVertex_zero]
      split
      · exact PlanarFootprintReach.refl hdot.1
      · exact planarFootprintReach_adj hdot.2 hdot.1 (plaquetteEdge_adj _ _).symm
    exact hlink.trans (hr.symm.trans hend)

/-- The actual projected planar footprint is a connected honeycomb patch
(Definition 3.1 [`def:footprint`], used at §3.1.2 [`sec:fattening`]). No patch-connectedness premise is assumed. -/
theorem footprintStackPattern_connected (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : HasFiberEnds 2 φ) (D : Finset Square) (hDne : D.Nonempty)
    (hD : SqStarConnected (D : Set Square)) :
    (honeycomb.induce (triangleSupport (footprintStackPattern φ D) : Set HexVertex)).Connected := by
  obtain ⟨a, ha⟩ := hDne
  have haS : a ∈ footprintStackNeighborhood D := by
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, ?_⟩
    simp [footprintSquareBlock, Prod.le_def]
  have haV := (planarFootprint_endpoints φ D (planarFootprintDot_mem φ D haS)).1
  let root : ↥(triangleSupport (footprintStackPattern φ D)) :=
    ⟨(planarFootprintDot φ a).1, haV⟩
  have hr (u : ↥(triangleSupport (footprintStackPattern φ D))) :
      (honeycomb.induce (triangleSupport (footprintStackPattern φ D) : Set HexVertex)).Reachable root u := by
    obtain ⟨x, hx, hux⟩ := planarFootprint_vertex_reaches_dot φ D u.property
    have hh := (planarFootprint_dots_connected φ (footprintStack_graph φ hm he) hm D hD haS hx).trans hux.symm
    obtain ⟨_, _, hh⟩ := hh
    exact hh
  letI : Nonempty ↥(triangleSupport (footprintStackPattern φ D)) := ⟨root⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

end
end TiltedIsing.Impl.Lozenge
