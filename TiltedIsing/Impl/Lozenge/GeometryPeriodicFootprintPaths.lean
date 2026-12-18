-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintCover
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths along the lifted reference footprint

The proof of Proposition 3.10 [`prop:periodic-witness`] joins reference dots along complete walls, replacing
a diagonal square step by two coordinate steps in `D‡`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge

open Set Metric TiltedIsing.Impl.Tetris
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The full lifted footprint region, before quotienting (the proof of Proposition 3.10 [`prop:periodic-witness`]).
All physical copies of selected quotient squares and faces are included. -/
def liftedFootprintRegion {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Set DiagonalPoint :=
  coveredRegion (surfacePlaquetteEdge φ.spin '' periodicFootprintFaces φ D)

/-- The anchor of the reference dot at a physical sorting square. -/
def PeriodicFootprintReference.dotAnchor {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) : DiagonalPoint :=
  latticePoint (surfacePlaquetteEdge φ.spin (φ.dot v)).1.1

/-- A reference face selected by the footprint contributes its whole rhombus. -/
theorem footprintFace_region_subset {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin)
    (hq : q ∈ periodicFootprintFaces φ D) :
    lozengeRegion (surfacePlaquetteEdge φ.spin q) ⊆ liftedFootprintRegion φ D := by
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, hx⟩

/-- Two points in one selected face are joined within the actual lifted footprint. -/
theorem footprintFace_joinedIn {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (q : SurfacePlaquette φ.spin)
    (hq : q ∈ periodicFootprintFaces φ D) {x y : DiagonalPoint}
    (hx : x ∈ lozengeRegion (surfacePlaquetteEdge φ.spin q))
    (hy : y ∈ lozengeRegion (surfacePlaquetteEdge φ.spin q)) :
    JoinedIn (liftedFootprintRegion φ D) x y := by
  have hpc (v : HexVertex) : IsPathConnected (triangleRegion v) :=
    (convex_convexHull ℝ _).isPathConnected ⟨_, latticePoint_mem_triangleRegion v⟩
  have hu := (hpc (surfacePlaquetteEdge φ.spin q).1).union
    (hpc (surfacePlaquetteEdge φ.spin q).2)
    (triangleRegion_adj_inter_nonempty (plaquetteEdge_adj q.val.1 q.val.2))
  exact (hu.joinedIn x hx y hy).mono (footprintFace_region_subset φ D q hq)

/-- A reference dot is selected whenever its sorting square is in `D‡`. -/
theorem footprintDot_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    φ.dot v ∈ periodicFootprintFaces φ D := by
  exact ⟨hv, trivial⟩

/-- Every face of a complete wall over an internal edge is selected. -/
theorem footprintWall_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (k : ℕ) (hk : k < (φ.wallRow v d).length) :
    (⟨(_, _), φ.wallFace v d k hk⟩ : SurfacePlaquette φ.spin) ∈ periodicFootprintFaces φ D := by
  refine ⟨hv, ?_⟩
  fin_cases d <;> exact hw

/-- Horizontal endpoints of the black triangle of any wall tile. -/
theorem wallRow_horizontal_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) (k : ℕ) :
    latticePoint ((φ.wallRow v d).start + k • (1, 0)) ∈
      lozengeRegion ((φ.wallRow v d).tile k) ∧
    latticePoint ((φ.wallRow v d).start + (k + 1) • (1, 0)) ∈
      lozengeRegion ((φ.wallRow v d).tile k) := by
  constructor
  · left
    convert latticePoint_mem_triangleRegion ((φ.wallRow v d).tile k).1 using 1
    fin_cases d <;> simp [StraightRow.tile, PeriodicFootprintReference.wallRow, rowStep, blackVertex]
  · left
    apply (mem_triangleRegion_iff _ _).mpr
    fin_cases d <;>
      simp [StraightRow.tile, PeriodicFootprintReference.wallRow, rowStep,
        latticePoint, blackVertex] <;> (repeat' constructor) <;> norm_num <;> linarith

/-- Consecutive reference wall faces give a path along the whole finite row. -/
theorem footprintWall_joinedIn {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hstart : latticePoint (φ.wallRow v d).start ∈ liftedFootprintRegion φ D) :
    JoinedIn (liftedFootprintRegion φ D) (latticePoint (φ.wallRow v d).start)
      (latticePoint ((φ.wallRow v d).start + (φ.wallRow v d).length • (1, 0))) := by
  suffices hh : ∀ k ≤ (φ.wallRow v d).length,
      JoinedIn (liftedFootprintRegion φ D) (latticePoint (φ.wallRow v d).start)
        (latticePoint ((φ.wallRow v d).start + k • (1, 0))) from hh _ le_rfl
  intro k
  induction k with
  | zero => intro _; simpa using JoinedIn.refl hstart
  | succ k ih =>
    intro hk
    have hk' : k < (φ.wallRow v d).length := by omega
    let q : SurfacePlaquette φ.spin := ⟨(_, _), φ.wallFace v d k hk'⟩
    have hxy := wallRow_horizontal_mem φ v d k
    have hqe : surfacePlaquetteEdge φ.spin q = (φ.wallRow v d).tile k :=
      (φ.wallRow_tile v d k).symm
    have hh := footprintFace_joinedIn φ D q (footprintWall_mem φ D v d hv hw k hk')
      (by rw [hqe]; exact hxy.1)
      (by rw [hqe]; exact hxy.2)
    exact (ih (by omega)).trans hh

/-- The finite wall row ends at the neighboring reference dots' horizontal
levels. These endpoints belong to the dots' actual closed rhombi. -/
theorem footprintWall_endpoints_in_dots {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    latticePoint ((φ.wallRow v d).start + (φ.wallRow v d).length • (1, 0)) ∈
      lozengeRegion (surfacePlaquetteEdge φ.spin (φ.dot v)) ∧
    latticePoint (φ.wallRow v d).start ∈
      lozengeRegion (surfacePlaquetteEdge φ.spin (φ.dot (sortingNeighbor v d))) := by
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
  constructor
  · rw [he]
    fin_cases d
    · left
      apply (mem_triangleRegion_iff _ _).mpr
      simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
        blackVertex, latticePoint]
      (repeat' constructor) <;> linarith
    · right
      apply (mem_triangleRegion_iff _ _).mpr
      simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
        whiteVertex, latticePoint]
      (repeat' constructor) <;> linarith
  · fin_cases d
    · right
      apply (mem_triangleRegion_iff _ _).mpr
      simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
        PeriodicFootprintReference.wallRow, sortingNeighbor, whiteVertex, latticePoint]
      (repeat' constructor) <;> linarith
    · left
      apply (mem_triangleRegion_iff _ _).mpr
      simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge, diagProj,
        PeriodicFootprintReference.wallRow, sortingNeighbor, blackVertex, latticePoint]
      (repeat' constructor) <;> linarith

/-- Consecutive sorting squares with an internal edge have their reference
dots joined along the intervening complete wall (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem footprintDots_joinedIn_neighbor {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : HexCoord) (d : Fin 2)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk (sortingNeighbor v d) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    JoinedIn (liftedFootprintRegion φ D) (φ.dotAnchor v) (φ.dotAnchor (sortingNeighbor v d)) := by
  have hend := footprintWall_endpoints_in_dots φ v d
  have ha := footprintFace_joinedIn φ D (φ.dot v) (footprintDot_mem φ D v hv)
    (Or.inl (latticePoint_mem_triangleRegion _)) hend.1
  have hb := footprintFace_joinedIn φ D (φ.dot (sortingNeighbor v d))
    (footprintDot_mem φ D _ hw) hend.2 (Or.inl (latticePoint_mem_triangleRegion _))
  have hwall := footprintWall_joinedIn φ D v d hv hw hb.source_mem
  exact ha.trans (hwall.symm.trans hb)

/-- Every square within two coordinate steps of a support square belongs to
the actual quotient neighborhood (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem mem_periodicFootprintNeighborhood_of_near {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (a b : HexCoord)
    (ha : QuotientAddGroup.mk a ∈ D) (hx : |b.1 - a.1| ≤ 2) (hy : |b.2 - a.2| ≤ 2) :
    QuotientAddGroup.mk b ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
  apply Finset.mem_biUnion.mpr
  refine ⟨QuotientAddGroup.mk a, ha, Finset.mem_image.mpr ⟨b - a, ?_, ?_⟩⟩
  · have hhx := abs_le.mp hx
    have hhy := abs_le.mp hy
    simp only [footprintOffsets, Finset.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub]
    omega
  · rw [← QuotientAddGroup.mk_add]
    congr 1
    abel

/-- Neighboring coordinate squares (including the zero step) have their dots
joined inside the lifted footprint. -/
theorem footprintDots_joinedIn_coordinate {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v w : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hw : QuotientAddGroup.mk w ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (hstep : |w.1 - v.1| + |w.2 - v.2| ≤ 1) :
    JoinedIn (liftedFootprintRegion φ D) (φ.dotAnchor v) (φ.dotAnchor w) := by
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
    apply JoinedIn.refl
    exact footprintFace_region_subset φ D (φ.dot v) (footprintDot_mem φ D v hv)
      (Or.inl (latticePoint_mem_triangleRegion _))
  · have he : w = sortingNeighbor v 0 := by ext <;> simp [sortingNeighbor] <;> omega
    subst w
    exact footprintDots_joinedIn_neighbor φ D v 0 hv hw
  · have he : v = sortingNeighbor w 0 := by ext <;> simp [sortingNeighbor] <;> omega
    subst v
    exact (footprintDots_joinedIn_neighbor φ D w 0 hw hv).symm
  · have he : w = sortingNeighbor v 1 := by ext <;> simp [sortingNeighbor] <;> omega
    subst w
    exact footprintDots_joinedIn_neighbor φ D v 1 hv hw
  · have he : v = sortingNeighbor w 1 := by ext <;> simp [sortingNeighbor] <;> omega
    subst v
    exact (footprintDots_joinedIn_neighbor φ D w 1 hw hv).symm

/-- A diagonal star step is replaced by two coordinate steps within `D‡`,
as in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem footprintDots_joinedIn_star {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v w : HexCoord)
    (hv : QuotientAddGroup.mk v ∈ D) (hw : QuotientAddGroup.mk w ∈ D)
    (hstep : sqStarGraph.Adj v w) :
    JoinedIn (liftedFootprintRegion φ D) (φ.dotAnchor v) (φ.dotAnchor w) := by
  have hx : (v.1 - w.1).natAbs ≤ 1 := by
    have hh := Nat.le_max_left (v.1 - w.1).natAbs (v.2 - w.2).natAbs
    exact hh.trans_eq hstep.2
  have hy : (v.2 - w.2).natAbs ≤ 1 := by
    have hh := Nat.le_max_right (v.1 - w.1).natAbs (v.2 - w.2).natAbs
    exact hh.trans_eq hstep.2
  have hxA : |w.1 - v.1| ≤ 1 := by
    rw [abs_sub_comm]
    simpa only [Int.natCast_natAbs, Nat.cast_one] using (Int.ofNat_le.mpr hx)
  have hyA : |w.2 - v.2| ≤ 1 := by
    rw [abs_sub_comm]
    simpa only [Int.natCast_natAbs, Nat.cast_one] using (Int.ofNat_le.mpr hy)
  have hvS := mem_periodicFootprintNeighborhood_of_near D v v hv (by simp) (by simp)
  have hwS := mem_periodicFootprintNeighborhood_of_near D w w hw (by simp) (by simp)
  have huS := mem_periodicFootprintNeighborhood_of_near D v (w.1, v.2) hv
    (by dsimp; linarith) (by simp)
  exact (footprintDots_joinedIn_coordinate φ D v (w.1, v.2) hvS huS (by simpa using hxA)).trans
    (footprintDots_joinedIn_coordinate φ D (w.1, v.2) w huS hwS (by simpa using hyA))

/-- Lift of the sorting-plane support to its square graph, used to express
noncontractible loops by nonzero deck displacements (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicSupportLift {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Set HexCoord :=
  {v | QuotientAddGroup.mk v ∈ D}

/-- Every lifted star walk in the support is realized by a path on the actual
reference footprint (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem footprintDots_joinedIn_walk {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    {a b : periodicSupportLift D}
    (p : (sqStarGraph.induce (periodicSupportLift D)).Walk a b) :
    JoinedIn (liftedFootprintRegion φ D) (φ.dotAnchor a.val) (φ.dotAnchor b.val) := by
  induction p with
  | @nil a =>
    have hv := mem_periodicFootprintNeighborhood_of_near D a.val a.val a.property (by simp) (by simp)
    exact JoinedIn.refl (footprintFace_region_subset φ D (φ.dot a.val)
      (footprintDot_mem φ D a.val hv) (Or.inl (latticePoint_mem_triangleRegion _)))
  | @cons a b c h p ih =>
    exact (footprintDots_joinedIn_star φ D a.val b.val a.property b.property h).trans ih

/-- A support contains a noncontractible loop precisely in the lifted-walk
sense of the proof of Proposition 3.10 [`prop:periodic-witness`]: its lift returns to a nonzero period translate. -/
def PeriodicSupportWraps {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Prop :=
  ∃ (a b : periodicSupportLift D) (p : HexCoord), p ≠ 0 ∧
    b.val = a.val + transversePeriods n Θ₁ Θ₂ p ∧
    Nonempty ((sqStarGraph.induce (periodicSupportLift D)).Walk a b)

/-- Reference sorting heights have the physical period's first-coordinate
offset. This identifies the deck displacement of the realized footprint loop. -/
theorem PeriodicFootprintReference.height_period {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord)
    (γ : ℤ × ℤ × ℤ) (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    φ.height (v + transverseProjection γ) = φ.height v + γ.1 := by
  have hp (z : ℤ) := φ.periodic (z, v.1, v.2) γ hγ
  have hg (z : ℤ) : (decide (z + γ.1 < φ.height (v + transverseProjection γ)) : Bool) =
      decide (z < φ.height v) := by
    have hpz := hp z
    change φ.spin (z + γ.1, v.1 + γ.2.1, v.2 + γ.2.2) = φ.spin (z, v.1, v.2) at hpz
    change φ.spin (z + γ.1, (v + γ.2).1, (v + γ.2).2) = φ.spin (z, v.1, v.2) at hpz
    rw [φ.graph (v + γ.2) (z + γ.1), φ.graph v z] at hpz
    exact hpz
  have hlow := hg (φ.height v - 1)
  have hupp := hg (φ.height v)
  have hl : φ.height v - 1 + γ.1 < φ.height (v + transverseProjection γ) := by
    simpa using hlow
  have hu : ¬φ.height v + γ.1 < φ.height (v + transverseProjection γ) := by
    simpa using hupp
  omega

/-- Dot anchors translate by Υγ under a physical period γ, the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem PeriodicFootprintReference.dotAnchor_period {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord)
    (γ : ℤ × ℤ × ℤ) (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) :
    φ.dotAnchor (v + transverseProjection γ) = φ.dotAnchor v + realHex (diagProj γ) := by
  simp only [PeriodicFootprintReference.dotAnchor, surfacePlaquetteEdge,
    PeriodicFootprintReference.dot]
  rw [φ.height_period v γ hγ]
  ext <;> simp [plaquetteEdge, diagProj, blackVertex, latticePoint, realHex,
    transverseProjection] <;> push_cast <;> ring

end
end TiltedIsing.Impl.Lozenge
