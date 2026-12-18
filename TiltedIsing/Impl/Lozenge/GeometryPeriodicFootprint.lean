-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicTiles
public import TiltedIsing.Impl.Lozenge.Footprint

/-!
# Quotient reference footprints and their complete wall stacks

The sorting direction in the proof of Proposition 3.10 [`prop:periodic-witness`] is the physical first coordinate.
The other coordinates index `TransverseTorus`, and plaquettes project to the
honeycomb by `plaquetteEdge`. No coordinate permutation is applied to
the physical period lattice.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set TiltedIsing.Impl.Tetris

noncomputable section

/-- The transverse projection has no kernel on physical periods, as used in
the proof of Proposition 3.10 [`prop:periodic-witness`]. Positive windings exclude a period parallel to the sorting axis. -/
theorem transversePeriods_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (transversePeriods n Θ₁ Θ₂) := by
  intro a b hab
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have ht : (Θ₁ : ℤ) ≠ 0 := by exact_mod_cast Θ₁.ne_zero
  have hy := congrArg Prod.fst hab
  have hz := congrArg Prod.snd hab
  change a.2 * (n : ℕ) = b.2 * (n : ℕ) at hy
  have h₂ := mul_right_cancel₀ hn hy
  have h₁ : a.1 * (Θ₁ : ℕ) = b.1 * (Θ₁ : ℕ) := by
    change -(a.1 * (Θ₁ : ℕ)) - a.2 * (Θ₂ : ℕ) =
      -(b.1 * (Θ₁ : ℕ)) - b.2 * (Θ₂ : ℕ) at hz
    rw [h₂] at hz
    omega
  exact Prod.ext (mul_right_cancel₀ ht h₁) h₂

/-- In the setting of the proof of Proposition 3.10 [`prop:periodic-witness`], a physical period with zero transverse
projection is zero. -/
theorem physicalPeriod_eq_zero_of_transverse (n Θ₁ Θ₂ : ℕ+)
    {γ : ℤ × ℤ × ℤ} (hγ : γ ∈ physicalLattice n Θ₁ Θ₂)
    (hzero : transverseProjection γ = 0) : γ = 0 := by
  obtain ⟨p, rfl⟩ := hγ
  have hp : transversePeriods n Θ₁ Θ₂ p = transversePeriods n Θ₁ Θ₂ 0 := by
    simpa [transversePeriods] using hzero
  rw [transversePeriods_injective n Θ₁ Θ₂ hp, map_zero]

/-- Physical periodicity and the monotone-surface hypotheses of the reference
in the proof of Proposition 3.10 [`prop:periodic-witness`]. Periodicity is stated on the whole lattice Γ. -/
structure PeriodicFootprintReference (n Θ₁ Θ₂ : ℕ+) where
  spin : (ℤ × ℤ × ℤ) → Bool
  monotone : Monotone3 spin
  ends : ∀ i : Fin 3, HasFiberEnds i spin
  periodic : ∀ c γ, γ ∈ physicalLattice n Θ₁ Θ₂ → spin (c + γ) = spin c

/-- Translating a reference face by a physical period remains a reference face
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def PeriodicFootprintReference.translateFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (γ : ℤ × ℤ × ℤ)
    (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    SurfacePlaquette φ.spin :=
  ⟨(q.val.1 + γ, q.val.2), by
    constructor
    · rw [φ.periodic _ _ hγ]; exact q.property.1
    · have heq : q.val.1 + γ + unitVec q.val.2 =
          (q.val.1 + unitVec q.val.2) + γ := by abel
      rw [heq, φ.periodic _ _ hγ]; exact q.property.2⟩

/-- Plaquette projection commutes with physical translation (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem plaquetteEdge_translate (c γ : ℤ × ℤ × ℤ) (i : Fin 3) :
    plaquetteEdge (c + γ) i =
      (translateHex (diagProj γ) (plaquetteEdge c i).1,
       translateHex (diagProj γ) (plaquetteEdge c i).2) := by
  fin_cases i <;>
    ext <;> simp [plaquetteEdge, diagProj, translateHex, blackVertex, whiteVertex] <;> ring

/-- Equality of projected quotient faces is exactly physical-period equivalence
on the reference surface (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicFootprintReference.projectFace_eq_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q r : SurfacePlaquette φ.spin) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r) ↔
    ∃ γ ∈ physicalLattice n Θ₁ Θ₂, q.val.1 = r.val.1 + γ ∧ q.val.2 = r.val.2 := by
  have black (s : SurfacePlaquette φ.spin) : (surfacePlaquetteEdge φ.spin s).1.2 = true := by
    rcases s with ⟨⟨c, i⟩, hs⟩
    fin_cases i <;> rfl
  have orient (s : SurfacePlaquette φ.spin) :
      edgeOrientation (surfacePlaquetteEdge φ.spin s).1
        (surfacePlaquetteEdge φ.spin s).2 = s.val.2 :=
    plaquetteEdge_orientation _ _
  constructor
  · intro h
    have ho : q.val.2 = r.val.2 := by
      simpa only [projectPeriodicTile, orient] using congrArg Prod.snd h
    have hb : quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).1 =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin r).1 := by
      simpa only [projectPeriodicTile, black, Bool.true_eq, ite_true] using congrArg Prod.fst h
    obtain ⟨p, hp⟩ := ((quotientHex_eq_iff _ _ _).mp hb).1
    let γ := physicalPeriods n Θ₁ Θ₂ p
    have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
    let r' := φ.translateFace γ hγ r
    have hcoord : (surfacePlaquetteEdge φ.spin q).1.1 =
        (surfacePlaquetteEdge φ.spin r').1.1 := by
      change _ = (plaquetteEdge (r.val.1 + γ) r.val.2).1.1
      rw [plaquetteEdge_translate]
      change _ = (surfacePlaquetteEdge φ.spin r).1.1 + diagonalPeriods n Θ₁ Θ₂ p
      rw [hp]
      abel
    have he : surfacePlaquetteEdge φ.spin q = surfacePlaquetteEdge φ.spin r' := by
      have hf : (surfacePlaquetteEdge φ.spin q).1 =
          (surfacePlaquetteEdge φ.spin r').1 := Prod.ext hcoord ((black q).trans (black r').symm)
      apply Prod.ext hf
      change (plaquetteEdge q.val.1 q.val.2).2 = (plaquetteEdge r'.val.1 r'.val.2).2
      rw [← lozengeNeighbor_edgeOrientation (plaquetteEdge_adj q.val.1 q.val.2),
        ← lozengeNeighbor_edgeOrientation (plaquetteEdge_adj r'.val.1 r'.val.2),
        plaquetteEdge_orientation, plaquetteEdge_orientation]
      change lozengeNeighbor (surfacePlaquetteEdge φ.spin q).1 q.val.2 = _
      rw [hf]
      exact congrArg (lozengeNeighbor (surfacePlaquetteEdge φ.spin r').1) ho
    have hqr := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1 he
    exact ⟨γ, hγ, congrArg (fun s : SurfacePlaquette φ.spin => s.val.1) hqr, ho⟩
  · rintro ⟨γ, hγ, hc, hi⟩
    simp only [projectPeriodicTile, black, ite_true, orient]
    change (quotientHex _ (plaquetteEdge q.val.1 q.val.2).1, q.val.2) =
      (quotientHex _ (plaquetteEdge r.val.1 r.val.2).1, r.val.2)
    rw [hc, hi, plaquetteEdge_translate]
    have hb : (plaquetteEdge r.val.1 r.val.2).1.2 = true := by
      rcases r with ⟨⟨c, i⟩, hr⟩
      fin_cases i <;> rfl
    simp only [translateHex, hb, ite_true]
    congr 1
    apply (quotientHex_eq_iff _ _ _).mpr
    constructor
    · change (plaquetteEdge r.val.1 r.val.2).1.1 + diagProj γ -
          (plaquetteEdge r.val.1 r.val.2).1.1 ∈ diagonalLattice n Θ₁ Θ₂
      convert (show diagonalProjection γ ∈ diagonalLattice n Θ₁ Θ₂ from by
        rw [diagonalLattice_eq_map]; exact ⟨γ, hγ, rfl⟩) using 1 <;> abel
    · exact hb.symm

/-- Quotient projection is injective on reference faces in one sorting column.
This is the row-injectivity argument in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem PeriodicFootprintReference.projectFace_injOn_column {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) :
    Set.InjOn (fun q : SurfacePlaquette φ.spin =>
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q))
      {q | transverseProjection q.val.1 = v} := by
  intro q hq r hr he
  obtain ⟨γ, hγ, hc, hi⟩ := (φ.projectFace_eq_iff q r).mp he
  have hz : transverseProjection γ = 0 := by
    have hp := congrArg transverseProjection hc
    rw [map_add, hq, hr] at hp
    exact add_left_cancel (hp.symm.trans (add_zero v).symm)
  have hg := physicalPeriod_eq_zero_of_transverse n Θ₁ Θ₂ hγ hz
  apply Subtype.ext
  exact Prod.ext (by simpa [hg] using hc) hi

/-- The height of a sorting column of the reference, §3.1.3 [`sec:periodic-hmsos`]. -/
def PeriodicFootprintReference.height {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) : ℤ :=
  sortingHeight φ.spin v

/-- The monotone reference is the graph of its sorting height. -/
theorem PeriodicFootprintReference.graph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (z : ℤ) :
    φ.spin (z, v.1, v.2) = decide (z < φ.height v) := by
  apply sortingHeight_graph φ.spin (φ.ends 0) _ v z
  intro c
  have hm := φ.monotone (c + unitVec 0) 0
  have hc : c + unitVec 0 - unitVec 0 = c := by abel
  rw [hc] at hm
  have hs : stepCube c 0 = c + unitVec 0 := by
    rcases c with ⟨x, y, z⟩
    simp [stepCube, setCubeCoord, cubeCoord, unitVec]
  rw [hs]
  cases h₁ : φ.spin (c + unitVec 0) <;> cases h₂ : φ.spin c <;> simp_all

/-- Positive neighboring transverse columns for the complete wall stacks,
the proof of Proposition 3.10 [`prop:periodic-witness`] (two outgoing coordinate edges per square). -/
def sortingNeighbor (v : HexCoord) (d : Fin 2) : HexCoord :=
  v + if d = 0 then (1, 0) else (0, 1)

/-- Sorting heights decrease across each positive transverse edge. -/
theorem PeriodicFootprintReference.height_neighbor_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    φ.height (sortingNeighbor v d) ≤ φ.height v := by
  have hocc : φ.spin (φ.height (sortingNeighbor v d) - 1,
      (sortingNeighbor v d).1, (sortingNeighbor v d).2) = true := by
    rw [φ.graph]; simp
  have hm := φ.monotone _ (if d = 0 then 1 else 2) hocc
  fin_cases d <;>
    simp [sortingNeighbor, unitVec] at hm <;>
    rw [φ.graph] at hm <;> simpa [sortingNeighbor] using hm

/-- A reference dot in the column indexed by `v`, the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
def PeriodicFootprintReference.dot {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) :
    SurfacePlaquette φ.spin :=
  ⟨((φ.height v - 1, v.1, v.2), 0), by
    constructor
    · rw [φ.graph]; simp
    · simp [unitVec]
      rw [φ.graph]
      simp [show ((0, 0) : ℤ × ℤ) = 0 from rfl]⟩

/-- The complete wall stack over a transverse coordinate edge, expressed as a
finite straight row in the honeycomb (the proof of Proposition 3.10 [`prop:periodic-witness`]). Its lower
endpoint is the smaller sorting height and its length is the height difference. -/
def PeriodicFootprintReference.wallRow {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) : StraightRow where
  start := if d = 0 then
      (φ.height (sortingNeighbor v d) - v.2 - 1, v.1 - v.2)
    else (φ.height (sortingNeighbor v d) - v.2 - 1, v.1 - v.2 - 1)
  orientation := if d = 0 then 1 else 2
  direction := 0
  length := (φ.height v - φ.height (sortingNeighbor v d)).toNat

/-- The tiles of a complete stack are exactly the physical wall faces at the
consecutive integer levels of the height interval (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicFootprintReference.wallRow_tile {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) (k : ℕ) :
    (φ.wallRow v d).tile k =
      plaquetteEdge (φ.height (sortingNeighbor v d) + k, v.1, v.2)
        (if d = 0 then 1 else 2) := by
  fin_cases d <;>
    ext <;> simp [wallRow, StraightRow.tile, rowStep, plaquetteEdge,
      blackVertex, whiteVertex, honeycombNeighborCoord, diagProj] <;> ring

/-- Every level in a complete wall stack is a face of the reference surface. -/
theorem PeriodicFootprintReference.wallFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2)
    (k : ℕ) (hk : k < (φ.wallRow v d).length) :
    IsSurfacePlaquette φ.spin (φ.height (sortingNeighbor v d) + k, v.1, v.2)
      (if d = 0 then 1 else 2) := by
  have hle := φ.height_neighbor_le v d
  have hk' : (k : ℤ) < φ.height v - φ.height (sortingNeighbor v d) := by
    simpa only [wallRow, Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using
      (Int.ofNat_lt.mpr hk)
  constructor
  · rw [φ.graph]; simp; omega
  · fin_cases d <;> simp [unitVec] <;>
      rw [φ.graph] <;> simp [sortingNeighbor] <;> omega

/-- A complete stack is a subset of the reference honeycomb matching. -/
theorem PeriodicFootprintReference.wallRow_subset {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    ((φ.wallRow v d).tiles : Set _) ⊆ surfacePlaquetteImage φ.spin := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  refine ⟨⟨(_, _), φ.wallFace v d k (Finset.mem_range.mp hk)⟩, ?_⟩
  exact (φ.wallRow_tile v d k).symm

/-- Every complete stack projects injectively, even when its tube does not,
the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem PeriodicFootprintReference.wallRow_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (d : Fin 2) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) ((φ.wallRow v d).tiles : Set _) := by
  intro e he f hf hef
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
  let q : SurfacePlaquette φ.spin := ⟨(_, _), φ.wallFace v d k (Finset.mem_range.mp hk)⟩
  let r : SurfacePlaquette φ.spin := ⟨(_, _), φ.wallFace v d l (Finset.mem_range.mp hl)⟩
  have hqr : q = r := φ.projectFace_injOn_column v rfl rfl (by
    rw [φ.wallRow_tile, φ.wallRow_tile] at hef
    exact hef)
  rw [φ.wallRow_tile, φ.wallRow_tile]
  exact congrArg (surfacePlaquetteEdge φ.spin) hqr

end
end TiltedIsing.Impl.Lozenge
