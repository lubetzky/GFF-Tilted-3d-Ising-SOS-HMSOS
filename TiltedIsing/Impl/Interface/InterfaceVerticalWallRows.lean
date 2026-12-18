-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosWitnessBridges
public import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Vertical complete walls of a monotone reference are straight rows

See the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`], where each assigned footprint
is read on `φ` and its complete stacks project to straight rows. Here a neighborhood edge of a
third-stage footprint carries a complete vertical wall of `φ`, and a neighborhood square
contributes the reference dot.  This module treats
the vertical (direction `x₃`) analogue of `PeriodicFootprintReference.wallRow` (direction `x₁`):
for a graph configuration `σ` with column height `H`, the faces of `σ` with normal `x_j`
(`j ∈ {x₁, x₂}`) over the column `x` are the cubes `(x, z)` with `H(x + e_j) ≤ z < H(x)`, and
their projected tiles form the `StraightRow` `verticalWallRow σ x j`; the dot over `x` is the
face at `z = H(x) - 1` of normal `x₃`.  Rows of a periodic reference project injectively to the
quotient because the physical lattice has no nonzero vertical period.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- The positive horizontal neighbour of a column in direction `j` (`0 ↦ x₁`, `1 ↦ x₂`). -/
def verticalNeighbor (x : Square) (j : Fin 2) : Square :=
  if j = 0 then (x.1 + 1, x.2) else (x.1, x.2 + 1)

/-- The normal direction (in `Fin 3`) of the vertical wall in direction `j`. -/
def verticalWallNormal (j : Fin 2) : Fin 3 := if j = 0 then 0 else 1

/-- The complete vertical wall of `σ` over the edge from the column `x` to its neighbour in
direction `j`, as a finite straight row of the honeycomb, listed from the top face down. -/
def verticalWallRow (σ : Cube → Bool) (x : Square) (j : Fin 2) : StraightRow where
  start := if j = 0 then
      (x.1 - TiltedIsing.columnHeight σ x + 1, x.2 - TiltedIsing.columnHeight σ x + 1)
    else (x.1 - TiltedIsing.columnHeight σ x, x.2 - TiltedIsing.columnHeight σ x + 1)
  orientation := verticalWallNormal j
  direction := 1
  length := (TiltedIsing.columnHeight σ x -
    TiltedIsing.columnHeight σ (verticalNeighbor x j)).toNat

/-- The dot (horizontal reference face) over the column `x`, as a honeycomb edge. -/
def verticalDotEdge (σ : Cube → Bool) (x : Square) : HexVertex × HexVertex :=
  plaquetteEdge (x.1, x.2, TiltedIsing.columnHeight σ x - 1) 2

theorem verticalWallRow_tile (σ : Cube → Bool) (x : Square) (j : Fin 2) (k : ℕ) :
    (verticalWallRow σ x j).tile k =
      plaquetteEdge (x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k) (verticalWallNormal j) := by
  fin_cases j <;>
    ext <;> simp [verticalWallRow, verticalWallNormal, StraightRow.tile, rowStep, plaquetteEdge,
      blackVertex, whiteVertex, honeycombNeighborCoord, diagProj] <;> ring

section Graph

variable {σ : Cube → Bool}

theorem verticalWallNormal_lt (j : Fin 2) : verticalWallNormal j ≠ 2 := by
  fin_cases j <;> simp [verticalWallNormal]

theorem unitVec_verticalWallNormal (x : Square) (z : ℤ) (j : Fin 2) :
    (x.1, x.2, z) + TiltedIsing.unitVec (verticalWallNormal j) =
      ((verticalNeighbor x j).1, (verticalNeighbor x j).2, z) := by
  fin_cases j <;> simp [verticalWallNormal, verticalNeighbor, TiltedIsing.unitVec]

/-- Heights decrease across positive horizontal edges of a monotone graph configuration. -/
theorem columnHeight_neighbor_le (hG : IsGraphConfiguration σ) (hm : IsMonotoneSurface σ)
    (x : Square) (j : Fin 2) :
    TiltedIsing.columnHeight σ (verticalNeighbor x j) ≤ TiltedIsing.columnHeight σ x := by
  by_contra hlt
  have hlt : TiltedIsing.columnHeight σ x < TiltedIsing.columnHeight σ (verticalNeighbor x j) :=
    not_le.mp hlt
  have hocc : σ ((verticalNeighbor x j).1, (verticalNeighbor x j).2,
      TiltedIsing.columnHeight σ x) = true := by
    rw [hG]; simpa using hlt
  have hstep : σ (stepCube (x.1, x.2, TiltedIsing.columnHeight σ x) (verticalWallNormal j)) = true := by
    have := unitVec_verticalWallNormal x (TiltedIsing.columnHeight σ x) j
    have hs : stepCube (x.1, x.2, TiltedIsing.columnHeight σ x) (verticalWallNormal j) =
        (x.1, x.2, TiltedIsing.columnHeight σ x) + TiltedIsing.unitVec (verticalWallNormal j) := by
      fin_cases j <;> simp [verticalWallNormal, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec]
    rw [hs, this]; exact hocc
  have hanti : AntitoneIn (verticalWallNormal j) σ := by
    fin_cases j
    · exact hm.1
    · exact hm.2.1
  have hle := hanti (x.1, x.2, TiltedIsing.columnHeight σ x)
  rw [hstep] at hle
  have hσ : σ (x.1, x.2, TiltedIsing.columnHeight σ x) = true := by
    by_contra hne
    have h' : σ (x.1, x.2, TiltedIsing.columnHeight σ x) = false := by simpa using hne
    rw [h'] at hle
    exact absurd hle (by decide)
  rw [hG] at hσ
  simp at hσ

/-- The faces of `σ` with normal `x_j` over the column `x`: the cube `(x, z)` has a face exactly
when `H(x + e_j) ≤ z < H(x)`. -/
theorem isSurfacePlaquette_wall_iff (hG : IsGraphConfiguration σ) (x : Square) (z : ℤ)
    (j : Fin 2) :
    IsSurfacePlaquette σ (x.1, x.2, z) (verticalWallNormal j) ↔
      TiltedIsing.columnHeight σ (verticalNeighbor x j) ≤ z ∧ z < TiltedIsing.columnHeight σ x := by
  unfold IsSurfacePlaquette
  rw [unitVec_verticalWallNormal x z j, hG x z, hG (verticalNeighbor x j) z]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  tauto

/-- The face of `σ` with normal `x₃` through the cube `(x, z)` is the dot at `z = H(x) - 1`. -/
theorem isSurfacePlaquette_dot_iff (hG : IsGraphConfiguration σ) (x : Square) (z : ℤ) :
    IsSurfacePlaquette σ (x.1, x.2, z) 2 ↔ z = TiltedIsing.columnHeight σ x - 1 := by
  unfold IsSurfacePlaquette
  have hc : (x.1, x.2, z) + TiltedIsing.unitVec 2 = (x.1, x.2, z + 1) := by
    simp [TiltedIsing.unitVec]
  rw [hc, hG x z, hG x (z + 1)]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  omega

theorem verticalWallRow_length_eq (hG : IsGraphConfiguration σ) (hm : IsMonotoneSurface σ)
    (x : Square) (j : Fin 2) :
    ((verticalWallRow σ x j).length : ℤ) =
      TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight σ (verticalNeighbor x j) := by
  have := columnHeight_neighbor_le hG hm x j
  simp only [verticalWallRow]
  omega

/-- Every level of the complete vertical wall is a face of `σ`. -/
theorem verticalWallRow_face (hG : IsGraphConfiguration σ) (hm : IsMonotoneSurface σ)
    (x : Square) (j : Fin 2) (k : ℕ) (hk : k < (verticalWallRow σ x j).length) :
    IsSurfacePlaquette σ (x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k)
      (verticalWallNormal j) := by
  have hlen := verticalWallRow_length_eq hG hm x j
  rw [isSurfacePlaquette_wall_iff hG]
  have : (k : ℤ) < (verticalWallRow σ x j).length := by exact_mod_cast hk
  omega

/-- Conversely, every face of `σ` with normal `x_j` over `x` is one of the row's levels. -/
theorem exists_verticalWallRow_tile (hG : IsGraphConfiguration σ) (hm : IsMonotoneSurface σ)
    (x : Square) (z : ℤ) (j : Fin 2)
    (hz : IsSurfacePlaquette σ (x.1, x.2, z) (verticalWallNormal j)) :
    ∃ k < (verticalWallRow σ x j).length,
      plaquetteEdge (x.1, x.2, z) (verticalWallNormal j) = (verticalWallRow σ x j).tile k := by
  have hlen := verticalWallRow_length_eq hG hm x j
  rw [isSurfacePlaquette_wall_iff hG] at hz
  refine ⟨(TiltedIsing.columnHeight σ x - 1 - z).toNat, ?_, ?_⟩
  · omega
  · rw [verticalWallRow_tile]
    have hk : (((TiltedIsing.columnHeight σ x - 1 - z).toNat : ℕ) : ℤ) =
        TiltedIsing.columnHeight σ x - 1 - z := Int.toNat_of_nonneg (by omega)
    have hz' : TiltedIsing.columnHeight σ x - 1 - (TiltedIsing.columnHeight σ x - 1 - z) = z := by
      ring
    rw [hk, hz']

/-- The tiles of a complete vertical wall are reference lozenges of `σ`. -/
theorem verticalWallRow_subset (hG : IsGraphConfiguration σ) (hm : IsMonotoneSurface σ)
    (x : Square) (j : Fin 2) :
    ((verticalWallRow σ x j).tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage σ := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  refine ⟨⟨((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - k), verticalWallNormal j),
    verticalWallRow_face hG hm x j k (Finset.mem_range.mp hk)⟩, ?_⟩
  exact (verticalWallRow_tile σ x j k).symm

/-- The dot over the column `x` is a reference lozenge of `σ`. -/
theorem verticalDotEdge_mem (hG : IsGraphConfiguration σ) (x : Square) :
    verticalDotEdge σ x ∈ surfacePlaquetteImage σ :=
  ⟨⟨((x.1, x.2, TiltedIsing.columnHeight σ x - 1), 2),
    (isSurfacePlaquette_dot_iff hG x _).mpr rfl⟩, rfl⟩

end Graph

section Periodic

variable {n Θ₁ Θ₂ : ℕ+}

/-- A physical period fixing the first two coordinates is zero: there is no vertical period. -/
theorem physicalPeriod_eq_zero_of_horizontal {γ : ℤ × ℤ × ℤ}
    (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) (h1 : γ.1 = 0) (h2 : γ.2.1 = 0) : γ = 0 := by
  obtain ⟨p, rfl⟩ := hγ
  have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have hp1 : p.1 = 0 := by
    have : p.1 * ((n : ℕ) : ℤ) = 0 := by simpa [physicalPeriods] using h1
    exact (mul_eq_zero.mp this).resolve_right hn
  have hp2 : p.2 = 0 := by
    have : p.2 * ((n : ℕ) : ℤ) = 0 := by simpa [physicalPeriods] using h2
    exact (mul_eq_zero.mp this).resolve_right hn
  have : p = 0 := Prod.ext hp1 hp2
  rw [this, map_zero]

/-- Complete vertical walls of a periodic reference project injectively to the quotient
(the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]: no nonzero vertical period). -/
theorem verticalWallRow_injective (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1) (x : Square) (j : Fin 2) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) ((verticalWallRow φ.1 x j).tiles : Set _) := by
  intro e he f hf hef
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
  let F := physicalFootprintReference φ hφ
  let q : SurfacePlaquette F.spin := ⟨((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - k),
    verticalWallNormal j), verticalWallRow_face hG hφ x j k (Finset.mem_range.mp hk)⟩
  let r : SurfacePlaquette F.spin := ⟨((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - l),
    verticalWallNormal j), verticalWallRow_face hG hφ x j l (Finset.mem_range.mp hl)⟩
  rw [verticalWallRow_tile, verticalWallRow_tile] at hef
  obtain ⟨γ, hγ, hc, -⟩ := (F.projectFace_eq_iff q r).mp hef
  have h1 : γ.1 = 0 := by
    have := congrArg Prod.fst hc
    simp [q, r] at this
    omega
  have h2 : γ.2.1 = 0 := by
    have := congrArg (fun c => c.2.1) hc
    simp [q, r] at this
    omega
  have h0 := physicalPeriod_eq_zero_of_horizontal hγ h1 h2
  rw [h0] at hc
  have hqr : q = r := Subtype.ext (Prod.ext (by simpa using hc) rfl)
  rw [verticalWallRow_tile, verticalWallRow_tile]
  exact congrArg (surfacePlaquetteEdge F.spin) hqr

end Periodic

end
end TiltedIsing.Impl.Interface
end
