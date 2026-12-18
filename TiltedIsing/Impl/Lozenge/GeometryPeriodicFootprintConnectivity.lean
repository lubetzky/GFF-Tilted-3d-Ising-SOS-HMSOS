-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea

/-!
# Edge connectivity of actual quotient footprints

The quotient footprint in the proof of Proposition 3.10 [`prop:periodic-witness`] must satisfy the original
stack-cover connectivity hypothesis. Connectivity is derived from the
support's square paths and the complete walls, rather than imposed on
the footprint as an additional assumption.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Reachability inside the actual footprint triangle support, with endpoint
membership included so proofs do not depend on choices of subtype witnesses. -/
def FootprintReach {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : Prop :=
  ∃ (hv : v ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (hw : w ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)),
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) : Set _)).Reachable ⟨v, hv⟩ ⟨w, hw⟩

theorem FootprintReach.refl {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {D : Finset (TransverseTorus n Θ₁ Θ₂)} {v}
    (hv : v ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) :
    FootprintReach φ D v v := ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

theorem FootprintReach.symm {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {D : Finset (TransverseTorus n Θ₁ Θ₂)} {v w} (h : FootprintReach φ D v w) :
    FootprintReach φ D w v := by
  obtain ⟨hv, hw, h⟩ := h; exact ⟨hw, hv, h.symm⟩

theorem FootprintReach.trans {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {D : Finset (TransverseTorus n Θ₁ Θ₂)} {u v w}
    (h : FootprintReach φ D u v) (h' : FootprintReach φ D v w) :
    FootprintReach φ D u w := by
  obtain ⟨hu, hv, h⟩ := h
  obtain ⟨_, hw, h'⟩ := h'
  exact ⟨hu, hw, h.trans h'⟩

/-- The quotient endpoints of every selected reference face are in the
actual footprint support. -/
theorem footprintFace_endpoints_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin)
    (hq : q ∈ periodicFootprintFaces φ D) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).1 ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) ∧
    quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).2 ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) := by
  classical
  have ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ periodicFootprintPattern φ D := by
    rw [← Finset.mem_coe, periodicFootprintPattern_coe]
    exact ⟨q, hq, rfl⟩
  have he := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
  constructor
  · exact Finset.mem_biUnion.mpr ⟨_, ht, by simp [he.1]⟩
  · exact Finset.mem_biUnion.mpr ⟨_, ht, by simp [he.2]⟩

/-- An actual honeycomb edge between selected triangles is a path edge in
the footprint's induced quotient graph. -/
theorem footprintReach_of_adj {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) {u v : HexVertex}
    (hu : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (hv : quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (ha : honeycomb.Adj u v) :
    FootprintReach φ D (quotientHex (diagonalLattice n Θ₁ Θ₂) u)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) v) :=
  ⟨hu, hv, SimpleGraph.Adj.reachable ((quotientHoneycomb_adj_iff _ _ _).mpr ⟨u, v, rfl, rfl, ha⟩)⟩

/-- The two triangles of a selected reference tile are joined in the footprint graph. -/
theorem footprintReach_face {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin)
    (hq : q ∈ periodicFootprintFaces φ D) :
    FootprintReach φ D (quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).2) :=
  footprintReach_of_adj φ D (footprintFace_endpoints_mem φ D q hq).1
    (footprintFace_endpoints_mem φ D q hq).2 (plaquetteEdge_adj _ _)

/-- The virtual vertex at integer level k of a complete wall: black for the
second normal and white for the third. The terminal vertex belongs to the
upper reference dot, including for a wall of zero length. -/
def wallChainVertex {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (v : HexCoord) (d : Fin 2) (k : ℕ) : HexVertex :=
  ((φ.wallRow v d).start + k • (1, 0), decide (d = 0))

/-- The last virtual wall vertex is an endpoint of the upper reference dot. -/
theorem wallChainVertex_last {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    wallChainVertex φ v d (φ.wallRow v d).length =
      if d = 0 then (surfacePlaquetteEdge φ.spin (φ.dot v)).1
      else (surfacePlaquetteEdge φ.spin (φ.dot v)).2 := by
  have hn : ((φ.wallRow v d).length : ℤ) = φ.height v - φ.height (sortingNeighbor v d) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (φ.height_neighbor_le v d))
  have he : (φ.wallRow v d).start + (φ.wallRow v d).length • (1, 0) =
      (φ.height v - v.2 - 1, v.1 - v.2 - (if d = 0 then 0 else 1)) := by
    apply Prod.ext
    · change (φ.wallRow v d).start.1 + ((φ.wallRow v d).length : ℤ) * 1 = _
      rw [hn]
      fin_cases d <;> simp [PeriodicFootprintReference.wallRow] <;> ring
    · change (φ.wallRow v d).start.2 + ((φ.wallRow v d).length : ℤ) * 0 = _
      fin_cases d <;> simp [PeriodicFootprintReference.wallRow]
  simp only [wallChainVertex, he]
  fin_cases d <;>
    ext <;> simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge,
      diagProj, blackVertex, whiteVertex] <;> omega

/-- A virtual vertex before the terminal level is an endpoint of its row tile. -/
theorem wallChainVertex_current {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) (k : ℕ) :
    wallChainVertex φ v d k =
      if d = 0 then ((φ.wallRow v d).tile k).1 else ((φ.wallRow v d).tile k).2 := by
  fin_cases d <;> simp [wallChainVertex, StraightRow.tile, PeriodicFootprintReference.wallRow,
    rowStep, honeycombNeighborCoord, blackVertex, whiteVertex]

/-- Every virtual chain vertex, including its terminal dot vertex, belongs to
this same footprint support. -/
theorem wallChainVertex_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (k : ℕ) (hk : k ≤ (φ.wallRow v d).length) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) (wallChainVertex φ v d k) ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) := by
  by_cases he : k = (φ.wallRow v d).length
  · rw [he, wallChainVertex_last]
    have hm := footprintFace_endpoints_mem φ D (φ.dot v) (footprintDot_mem φ D v hv)
    fin_cases d <;> simp_all
  · have hk' : k < (φ.wallRow v d).length := by omega
    let q : SurfacePlaquette φ.spin := ⟨(_, _), φ.wallFace v d k hk'⟩
    have hm := footprintFace_endpoints_mem φ D q (footprintWall_mem φ D v d hv hw k hk')
    have hqe : surfacePlaquetteEdge φ.spin q = (φ.wallRow v d).tile k := (φ.wallRow_tile _ _ _).symm
    rw [hqe] at hm
    rw [wallChainVertex_current]
    fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
    · exact hm.1
    · exact hm.2

/-- The other triangle in a wall tile joins to the next virtual chain vertex. -/
theorem wallChainVertex_step_adj {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) (k : ℕ) :
    honeycomb.Adj
      (if d = 0 then ((φ.wallRow v d).tile k).2 else ((φ.wallRow v d).tile k).1)
      (wallChainVertex φ v d (k + 1)) := by
  fin_cases d
  · change honeycomb.Adj (whiteVertex _) (blackVertex _)
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨2, ?_⟩
    ext <;> simp [StraightRow.tile, PeriodicFootprintReference.wallRow, rowStep,
      wallChainVertex, honeycombWhiteNeighborCoord, honeycombNeighborCoord,
      blackVertex, whiteVertex] <;> ring
  · change honeycomb.Adj (blackVertex _) (whiteVertex _)
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [StraightRow.tile, PeriodicFootprintReference.wallRow, rowStep,
      wallChainVertex, honeycombWhiteNeighborCoord, honeycombNeighborCoord,
      blackVertex, whiteVertex] <;> ring

/-- Each virtual step is a path of two actual honeycomb edges inside the
footprint triangle support. -/
theorem footprintReach_wall_step {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (k : ℕ) (hk : k < (φ.wallRow v d).length) :
    FootprintReach φ D (quotientHex _ (wallChainVertex φ v d k))
      (quotientHex _ (wallChainVertex φ v d (k + 1))) := by
  let q : SurfacePlaquette φ.spin := ⟨(_, _), φ.wallFace v d k hk⟩
  have hq := footprintWall_mem φ D v d hv hw k hk
  have hqe : surfacePlaquetteEdge φ.spin q = (φ.wallRow v d).tile k := (φ.wallRow_tile _ _ _).symm
  have hm := footprintFace_endpoints_mem φ D q hq
  have hf := footprintReach_face φ D q hq
  rw [hqe] at hm hf
  have hc : wallChainVertex φ v d k =
      if d = 0 then ((φ.wallRow v d).tile k).1 else ((φ.wallRow v d).tile k).2 := by
    fin_cases d <;> simp [wallChainVertex, StraightRow.tile, PeriodicFootprintReference.wallRow,
      rowStep, honeycombNeighborCoord, blackVertex, whiteVertex]
  have ho : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (if d = 0 then ((φ.wallRow v d).tile k).2 else ((φ.wallRow v d).tile k).1) ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) := by
    fin_cases d <;> simp_all
  have hnext := wallChainVertex_mem φ D v d hv hw (k + 1) (by omega)
  have hbridge := footprintReach_of_adj φ D ho hnext (wallChainVertex_step_adj φ v d k)
  apply FootprintReach.trans (w := quotientHex _ (wallChainVertex φ v d (k + 1))) ?_ hbridge
  rw [hc]
  fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
  · exact hf
  · exact hf.symm

/-- The complete wall chain reaches the upper reference dot. -/
theorem footprintReach_wall_chain {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    FootprintReach φ D (quotientHex _ (wallChainVertex φ v d 0))
      (quotientHex _ (wallChainVertex φ v d (φ.wallRow v d).length)) := by
  suffices hh : ∀ k ≤ (φ.wallRow v d).length,
      FootprintReach φ D (quotientHex _ (wallChainVertex φ v d 0))
        (quotientHex _ (wallChainVertex φ v d k)) from hh _ le_rfl
  intro k
  induction k with
  | zero => intro _; exact FootprintReach.refl (wallChainVertex_mem φ D v d hv hw 0 (by omega))
  | succ k ih =>
    intro hk
    exact (ih (by omega)).trans (footprintReach_wall_step φ D v d hv hw k (by omega))

/-- The first virtual wall vertex is adjacent to an endpoint of the lower dot. -/
theorem wallChainVertex_first_adj_dot {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    honeycomb.Adj (wallChainVertex φ v d 0)
      (if d = 0 then (surfacePlaquetteEdge φ.spin (φ.dot (sortingNeighbor v d))).2
        else (surfacePlaquetteEdge φ.spin (φ.dot (sortingNeighbor v d))).1) := by
  fin_cases d
  · change honeycomb.Adj (blackVertex _) (whiteVertex _)
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨2, ?_⟩
    ext <;> simp [wallChainVertex, PeriodicFootprintReference.wallRow,
      surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
      sortingNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] <;> ring
  · change honeycomb.Adj (whiteVertex _) (blackVertex _)
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [wallChainVertex, PeriodicFootprintReference.wallRow,
      surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
      sortingNeighbor, honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> ring

/-- The black triangle of the reference dot at a sorting square. -/
def footprintDotVertex {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (v : HexCoord) : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  quotientHex _ (surfacePlaquetteEdge φ.spin (φ.dot v)).1

/-- The black dot triangle belongs to the footprint whenever its square is selected. -/
theorem footprintDotVertex_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    footprintDotVertex φ v ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) :=
  (footprintFace_endpoints_mem φ D (φ.dot v) (footprintDot_mem φ D v hv)).1

/-- Neighboring internal sorting squares have their dots joined by actual
honeycomb edges in the footprint (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem footprintReach_dots_neighbor {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    FootprintReach φ D (footprintDotVertex φ v) (footprintDotVertex φ (sortingNeighbor v d)) := by
  have hvdot := footprintReach_face φ D (φ.dot v) (footprintDot_mem φ D v hv)
  have hwdot := footprintReach_face φ D (φ.dot (sortingNeighbor v d)) (footprintDot_mem φ D _ hw)
  have hwmem := footprintFace_endpoints_mem φ D (φ.dot (sortingNeighbor v d)) (footprintDot_mem φ D _ hw)
  have hfirst := wallChainVertex_mem φ D v d hv hw 0 (Nat.zero_le _)
  have hother : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (if d = 0 then (surfacePlaquetteEdge φ.spin (φ.dot (sortingNeighbor v d))).2
        else (surfacePlaquetteEdge φ.spin (φ.dot (sortingNeighbor v d))).1) ∈
      periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) := by
    fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
    · exact hwmem.2
    · exact hwmem.1
  have hb := footprintReach_of_adj φ D hfirst hother (wallChainVertex_first_adj_dot φ v d)
  have hchain := (footprintReach_wall_chain φ D v d hv hw).symm
  have hupper : FootprintReach φ D (footprintDotVertex φ v)
      (quotientHex _ (wallChainVertex φ v d (φ.wallRow v d).length)) := by
    rw [wallChainVertex_last]
    fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
    · exact FootprintReach.refl (footprintDotVertex_mem φ D v hv)
    · exact hvdot
  apply hupper.trans (hchain.trans (hb.trans ?_))
  fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
  · exact hwdot.symm
  · exact FootprintReach.refl (footprintDotVertex_mem φ D _ hw)

/-- A coordinate step, in either direction, is realized in the actual
footprint graph whenever its two squares are selected. -/
theorem footprintReach_dots_coordinate {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v w : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk w ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hstep : |w.1 - v.1| + |w.2 - v.2| ≤ 1) :
    FootprintReach φ D (footprintDotVertex φ v) (footprintDotVertex φ w) := by
  have hx₁ := le_abs_self (w.1 - v.1)
  have hx₂ := neg_abs_le (w.1 - v.1)
  have hy₁ := le_abs_self (w.2 - v.2)
  have hy₂ := neg_abs_le (w.2 - v.2)
  have hx₀ := abs_nonneg (w.1 - v.1)
  have hy₀ := abs_nonneg (w.2 - v.2)
  have hcases : (w.1 = v.1 ∧ w.2 = v.2) ∨
      (w.1 = v.1 + 1 ∧ w.2 = v.2) ∨ (v.1 = w.1 + 1 ∧ v.2 = w.2) ∨
      (w.1 = v.1 ∧ w.2 = v.2 + 1) ∨ (v.1 = w.1 ∧ v.2 = w.2 + 1) := by omega
  rcases hcases with h | h | h | h | h
  · have he : w = v := Prod.ext h.1 h.2
    subst w
    exact FootprintReach.refl (footprintDotVertex_mem φ D v hv)
  · have he : w = sortingNeighbor v 0 := by ext <;> simp [sortingNeighbor] <;> omega
    subst w
    exact footprintReach_dots_neighbor φ D v 0 hv hw
  · have he : v = sortingNeighbor w 0 := by ext <;> simp [sortingNeighbor] <;> omega
    subst v
    exact (footprintReach_dots_neighbor φ D w 0 hw hv).symm
  · have he : w = sortingNeighbor v 1 := by ext <;> simp [sortingNeighbor] <;> omega
    subst w
    exact footprintReach_dots_neighbor φ D v 1 hv hw
  · have he : v = sortingNeighbor w 1 := by ext <;> simp [sortingNeighbor] <;> omega
    subst v
    exact (footprintReach_dots_neighbor φ D w 1 hw hv).symm

/-- A star step in the original support gives a honeycomb path between
reference dots, with its coordinate detour lying in `D‡`. -/
theorem footprintReach_dots_star {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v w : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ D) (hw : QuotientAddGroup.mk w ∈ D)
    (hstep : sqStarGraph.Adj v w) :
    FootprintReach φ D (footprintDotVertex φ v) (footprintDotVertex φ w) := by
  have hx : (v.1 - w.1).natAbs ≤ 1 := (Nat.le_max_left _ _).trans_eq hstep.2
  have hy : (v.2 - w.2).natAbs ≤ 1 := (Nat.le_max_right _ _).trans_eq hstep.2
  have hxA : |w.1 - v.1| ≤ 1 := by
    rw [abs_sub_comm]; simpa only [Int.natCast_natAbs, Nat.cast_one] using (Int.ofNat_le.mpr hx)
  have hyA : |w.2 - v.2| ≤ 1 := by
    rw [abs_sub_comm]; simpa only [Int.natCast_natAbs, Nat.cast_one] using (Int.ofNat_le.mpr hy)
  have hvS := mem_periodicFootprintNeighborhood_of_near D v v hv (by simp) (by simp)
  have hwS := mem_periodicFootprintNeighborhood_of_near D w w hw (by simp) (by simp)
  have huS := mem_periodicFootprintNeighborhood_of_near D v (w.1, v.2) hv (by dsimp; linarith) (by simp)
  exact (footprintReach_dots_coordinate φ D v (w.1, v.2) hvS huS (by simpa using hxA)).trans
    (footprintReach_dots_coordinate φ D (w.1, v.2) w huS hwS (by simpa using hyA))

/-- Reference dot triangles do not depend on the chosen lift of their sorting square. -/
theorem footprintDotVertex_eq_of_class {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v w : HexCoord)
    (he : (QuotientAddGroup.mk v : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk w) :
    footprintDotVertex φ v = footprintDotVertex φ w := by
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hv : v = w + transverseProjection γ := by
    change v = w + transversePeriods n Θ₁ Θ₂ p
    rw [hp]; abel
  have hc : (φ.dot v).val.1 = (φ.dot w).val.1 + γ := by
    rw [hv]
    have hh := φ.height_period w γ hγ
    change (φ.height (w + transverseProjection γ) - 1,
      (w + transverseProjection γ).1, (w + transverseProjection γ).2) =
      (φ.height w - 1, w.1, w.2) + γ
    rw [hh]
    ext <;> simp [transverseProjection] <;> ring
  have ht := (φ.projectFace_eq_iff (φ.dot v) (φ.dot w)).mpr ⟨γ, hγ, hc, rfl⟩
  have hep := congrArg Prod.fst ht
  rw [(surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin (φ.dot v)).1,
    (surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin (φ.dot w)).1] at hep
  exact hep

/-- Quotient star-connectedness in lifted-walk form. The endpoint of a lifted
path may be any lift of the target square; requiring the same lift would
incorrectly exclude supports crossing the period cell (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def PeriodicSupportConnected {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Prop :=
  D.Nonempty ∧ ∀ a b : periodicSupportLift D,
    ∃ c : periodicSupportLift D,
      (QuotientAddGroup.mk c.val : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk b.val ∧
      Nonempty ((sqStarGraph.induce (periodicSupportLift D)).Walk a c)

/-- A lifted support walk joins its actual reference dot triangles. -/
theorem footprintReach_dots_walk {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) {a b : periodicSupportLift D}
    (p : (sqStarGraph.induce (periodicSupportLift D)).Walk a b) :
    FootprintReach φ D (footprintDotVertex φ a.val) (footprintDotVertex φ b.val) := by
  induction p with
  | @nil a =>
    exact FootprintReach.refl (footprintDotVertex_mem φ D a.val
      (mem_periodicFootprintNeighborhood_of_near D a.val a.val a.property (by simp) (by simp)))
  | @cons a b c h p ih =>
    exact (footprintReach_dots_star φ D a.val b.val a.property b.property h).trans ih

/-- Dots at original support squares are in one footprint component. -/
theorem footprintReach_dots_core {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : PeriodicSupportConnected D)
    (a b : HexCoord) (ha : QuotientAddGroup.mk a ∈ D) (hb : QuotientAddGroup.mk b ∈ D) :
    FootprintReach φ D (footprintDotVertex φ a) (footprintDotVertex φ b) := by
  obtain ⟨c, hc, ⟨p⟩⟩ := hD.2 ⟨a, ha⟩ ⟨b, hb⟩
  have hh := footprintReach_dots_walk φ D p
  rwa [footprintDotVertex_eq_of_class φ c.val b hc] at hh

/-- Five consecutive coordinate positions in `D‡` are connected through their dots. -/
theorem footprintReach_dots_five {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (f : ℤ → HexCoord)
    (hmem : ∀ k, -2 ≤ k → k ≤ 2 → QuotientAddGroup.mk (f k) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hunit : ∀ i j, |j - i| ≤ 1 → |(f j).1 - (f i).1| + |(f j).2 - (f i).2| ≤ 1)
    (k : ℤ) (hk₀ : -2 ≤ k) (hk₁ : k ≤ 2) :
    FootprintReach φ D (footprintDotVertex φ (f 0)) (footprintDotVertex φ (f k)) := by
  have hs (i j : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) (hij : |j - i| ≤ 1) :=
    footprintReach_dots_coordinate φ D (f i) (f j) (hmem i hi.1 hi.2) (hmem j hj.1 hj.2) (hunit i j hij)
  interval_cases k
  · exact (hs 0 (-1) (by norm_num) (by norm_num) (by norm_num)).trans
      (hs (-1) (-2) (by norm_num) (by norm_num) (by norm_num))
  · exact hs 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  · exact FootprintReach.refl (footprintDotVertex_mem φ D _ (hmem 0 (by norm_num) (by norm_num)))
  · exact hs 0 1 (by norm_num) (by norm_num) (by norm_num)
  · exact (hs 0 1 (by norm_num) (by norm_num) (by norm_num)).trans
      (hs 1 2 (by norm_num) (by norm_num) (by norm_num))

/-- Every square of `D‡` joins the support square whose radius-two box selected it. -/
theorem footprintReach_dots_near {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (a b : HexCoord)
    (ha : QuotientAddGroup.mk a ∈ D) (hx : |b.1 - a.1| ≤ 2) (hy : |b.2 - a.2| ≤ 2) :
    FootprintReach φ D (footprintDotVertex φ a) (footprintDotVertex φ b) := by
  have hh := footprintReach_dots_five φ D (fun k => (a.1 + k, a.2))
    (fun k hk₀ hk₁ => mem_periodicFootprintNeighborhood_of_near D a (a.1 + k, a.2) ha
      (by dsimp; simp only [add_sub_cancel_left]; exact abs_le.mpr ⟨hk₀, hk₁⟩) (by simp))
    (by intro i j hij; simpa using hij)
    (b.1 - a.1) (abs_le.mp hx).1 (abs_le.mp hx).2
  have hv := footprintReach_dots_five φ D (fun k => (b.1, a.2 + k))
    (fun k hk₀ hk₁ => mem_periodicFootprintNeighborhood_of_near D a (b.1, a.2 + k) ha hx
      (by dsimp; simp only [add_sub_cancel_left]; exact abs_le.mpr ⟨hk₀, hk₁⟩))
    (by intro i j hij; simpa using hij)
    (b.2 - a.2) (abs_le.mp hy).1 (abs_le.mp hy).2
  have hxe : a.1 + (b.1 - a.1) = b.1 := by omega
  have hye : a.2 + (b.2 - a.2) = b.2 := by omega
  simp only [add_zero, hxe, hye] at hh hv
  exact hh.trans hv

/-- Every selected neighborhood dot joins some original-support dot. -/
theorem footprintReach_dots_to_core {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (b : HexCoord)
    (hb : QuotientAddGroup.mk b ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    ∃ a : HexCoord, QuotientAddGroup.mk a ∈ D ∧
      FootprintReach φ D (footprintDotVertex φ a) (footprintDotVertex φ b) := by
  classical
  obtain ⟨u, hu, hut⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hut
  let a := footprintSquareLift u
  have ha : QuotientAddGroup.mk a ∈ D := by simpa [a] using hu
  have hnear := footprintReach_dots_near φ D a (a + t) ha
    (by have hh := Finset.mem_Icc.mp ht; simp only [Prod.le_def] at hh;
        dsimp; rw [add_sub_cancel_left]; exact abs_le.mpr ⟨hh.1.1, hh.2.1⟩)
    (by have hh := Finset.mem_Icc.mp ht; simp only [Prod.le_def] at hh;
        dsimp; rw [add_sub_cancel_left]; exact abs_le.mpr ⟨hh.1.2, hh.2.2⟩)
  have hclass : (QuotientAddGroup.mk (a + t) : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk b := by
    rw [QuotientAddGroup.mk_add, show QuotientAddGroup.mk a = u from footprintSquareLift_mk u]
    exact he
  exact ⟨a, ha, (footprintDotVertex_eq_of_class φ (a + t) b hclass) ▸ hnear⟩

/-- A prefix of a complete wall chain lies inside the actual footprint graph. -/
theorem footprintReach_wall_prefix {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (k : ℕ) (hk : k ≤ (φ.wallRow v d).length) :
    FootprintReach φ D (quotientHex _ (wallChainVertex φ v d 0))
      (quotientHex _ (wallChainVertex φ v d k)) := by
  induction k with
  | zero => exact FootprintReach.refl (wallChainVertex_mem φ D v d hv hw 0 (by omega))
  | succ k ih => exact (ih (by omega)).trans (footprintReach_wall_step φ D v d hv hw k (by omega))

/-- Every reference face selected by the footprint joins its base column's dot. -/
theorem footprintReach_face_dot {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin)
    (hq : q ∈ periodicFootprintFaces φ D) :
    FootprintReach φ D (quotientHex _ (surfacePlaquetteEdge φ.spin q).1)
      (footprintDotVertex φ (transverseProjection q.val.1)) := by
  let v := transverseProjection q.val.1
  have hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := hq.1
  obtain hd | ⟨d, hi, htile⟩ := φ.face_in_column q v rfl
  · rw [hd]
    exact FootprintReach.refl (footprintDotVertex_mem φ D v hv)
  · have hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
      have hh := hq.2
      rw [hi] at hh
      fin_cases d <;> exact hh
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp htile
    have hk' := Finset.mem_range.mp hk
    have hf := footprintReach_face φ D q hq
    have hfirst := (footprintFace_endpoints_mem φ D q hq).1
    have hstart : FootprintReach φ D (quotientHex _ (surfacePlaquetteEdge φ.spin q).1)
        (quotientHex _ (wallChainVertex φ v d k)) := by
      rw [wallChainVertex_current, he]
      fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
      · exact FootprintReach.refl hfirst
      · exact hf
    have hpref := footprintReach_wall_prefix φ D v d hv hw k hk'.le
    have hall := footprintReach_wall_chain φ D v d hv hw
    have hend : FootprintReach φ D
        (quotientHex _ (wallChainVertex φ v d (φ.wallRow v d).length)) (footprintDotVertex φ v) := by
      rw [wallChainVertex_last]
      fin_cases d <;> simp only [Fin.isValue, ↓reduceIte]
      · exact FootprintReach.refl (footprintDotVertex_mem φ D v hv)
      · exact (footprintReach_face φ D (φ.dot v) (footprintDot_mem φ D v hv)).symm
    exact hstart.trans (hpref.symm.trans (hall.trans hend))

/-- Every footprint triangle reaches one of its selected reference dots. -/
theorem footprintVertex_reaches_dot {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (u : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hu : u ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) :
    ∃ v : HexCoord, QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D ∧
      FootprintReach φ D u (footprintDotVertex φ v) := by
  classical
  obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
  have ht' : t ∈ periodicFootprintTiles φ D := by
    simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using ht
  obtain ⟨q, hq, rfl⟩ := ht'
  have he := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  refine ⟨transverseProjection q.val.1, hq.1, ?_⟩
  have hdot := footprintReach_face_dot φ D q hq
  rcases hu with hu | hu
  · rw [hu, he.1]; exact hdot
  · rw [hu, he.2]; exact (footprintReach_face φ D q hq).symm.trans hdot

/-- The actual quotient footprint of a connected sorting support is a
connected honeycomb patch; the stack-cover connectivity premise is derived. -/
theorem periodicFootprintPattern_connected {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : PeriodicSupportConnected D) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) : Set _)).Connected := by
  obtain ⟨a, ha⟩ := hD.1
  let v := footprintSquareLift a
  have hv : QuotientAddGroup.mk v ∈ D := by simpa [v] using ha
  have hvS := mem_periodicFootprintNeighborhood_of_near D v v hv (by simp) (by simp)
  have hroot := footprintDotVertex_mem φ D v hvS
  let root : ↥(periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) :=
    ⟨footprintDotVertex φ v, hroot⟩
  have hr (u : ↥(periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))) :
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) : Set _)).Reachable root u := by
    obtain ⟨w, hw, hUw⟩ := footprintVertex_reaches_dot φ D u.val u.property
    obtain ⟨b, hb, hbw⟩ := footprintReach_dots_to_core φ D w hw
    have hh := (footprintReach_dots_core φ D hD v b hv hb).trans (hbw.trans hUw.symm)
    obtain ⟨_, _, hh⟩ := hh
    exact hh
  letI : Nonempty ↥(periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) := ⟨root⟩
  exact ⟨fun u w => (hr u).symm.trans (hr w)⟩

end
end TiltedIsing.Impl.Lozenge
