-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lattice.PeriodInjective
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Lozenge.Honeycomb
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Period lattices on the diagonal coordinates

The three lattices and the transverse cover are those of
§3.1.3 [`sec:periodic-hmsos`]. The frozen lattice uses the negatives of
the displayed generators; its subgroup is unchanged.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Integer diagonal projection as an additive homomorphism (§3.1.3 [`sec:periodic-hmsos`]). -/
def diagonalProjection : (ℤ × ℤ × ℤ) →+ HexCoord where
  toFun := diagProj
  map_zero' := rfl
  map_add' x y := by ext <;> simp [diagProj] <;> ring

/-- Projection along the first sorting coordinate (§3.1.3 [`sec:periodic-hmsos`]). -/
def transverseProjection : (ℤ × ℤ × ℤ) →+ HexCoord where
  toFun c := c.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The physical period parameterization, with the frozen generator signs
(§3.1.3 [`sec:periodic-hmsos`]). -/
def physicalPeriods (n Θ₁ Θ₂ : ℕ+) : HexCoord →+ (ℤ × ℤ × ℤ) where
  toFun p := (p.1 * (n : ℕ), p.2 * (n : ℕ),
    -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ))
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp <;> ring

/-- The physical lattice Γ of §3.1.3 [`sec:periodic-hmsos`], on the frozen carrier. -/
abbrev physicalLattice (n Θ₁ Θ₂ : ℕ+) : AddSubgroup (ℤ × ℤ × ℤ) :=
  (physicalPeriods n Θ₁ Θ₂).range

/-- Compatibility with the frozen period predicate. -/
theorem mem_physicalLattice (n Θ₁ Θ₂ : ℕ+) (v : ℤ × ℤ × ℤ) :
    v ∈ physicalLattice n Θ₁ Θ₂ ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), h.symm⟩

/-- The transverse period homomorphism, §3.1.3 [`sec:periodic-hmsos`]. -/
def transversePeriods (n Θ₁ Θ₂ : ℕ+) : HexCoord →+ HexCoord :=
  transverseProjection.comp (physicalPeriods n Θ₁ Θ₂)

/-- Coordinate formula for transverse periods. -/
theorem transversePeriods_apply (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    transversePeriods n Θ₁ Θ₂ p =
      (p.2 * (n : ℕ), -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)) := rfl

/-- The diagonal period homomorphism in the existing honeycomb coordinates,
§3.1.3 [`sec:periodic-hmsos`]. -/
def diagonalPeriods (n Θ₁ Θ₂ : ℕ+) : HexCoord →+ HexCoord :=
  diagonalProjection.comp (physicalPeriods n Θ₁ Θ₂)

/-- Coordinate formula for the projected periods. -/
theorem diagonalPeriods_apply (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) :
    diagonalPeriods n Θ₁ Θ₂ p =
      (p.1 * (n : ℕ) + p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ),
       p.2 * (n : ℕ) + p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by
  change (p.1 * (n : ℕ) - (-(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)),
    p.2 * (n : ℕ) - (-(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ))) = _
  ext <;> dsimp <;> ring

/-- Γ_s, the projection of Γ along the sorting direction (§3.1.3 [`sec:periodic-hmsos`]). -/
abbrev transverseLattice (n Θ₁ Θ₂ : ℕ+) : AddSubgroup HexCoord :=
  (transversePeriods n Θ₁ Θ₂).range

/-- ΥΓ on the coordinate carrier of the honeycomb (§3.1.3 [`sec:periodic-hmsos`]). -/
abbrev diagonalLattice (n Θ₁ Θ₂ : ℕ+) : AddSubgroup HexCoord :=
  (diagonalPeriods n Θ₁ Θ₂).range

/-- The transverse square torus T_s (§3.1.3 [`sec:periodic-hmsos`]). -/
abbrev TransverseTorus (n Θ₁ Θ₂ : ℕ+) := HexCoord ⧸ transverseLattice n Θ₁ Θ₂

/-- Lattice sites of the diagonal tiling torus T_d (§3.1.3 [`sec:periodic-hmsos`]).
Its continuous flat realization is separate from these triangle coordinates. -/
abbrev DiagonalTorus (n Θ₁ Θ₂ : ℕ+) := HexCoord ⧸ diagonalLattice n Θ₁ Θ₂

/-- The two displayed source generators of Γ_s (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem transversePeriods_generators (n Θ₁ Θ₂ : ℕ+) :
    transversePeriods n Θ₁ Θ₂ (-1, 0) = (0, ((Θ₁ : ℕ) : ℤ)) ∧
    transversePeriods n Θ₁ Θ₂ (0, -1) = (-((n : ℕ) : ℤ), ((Θ₂ : ℕ) : ℤ)) := by
  simp [transversePeriods, physicalPeriods, transverseProjection]

/-- Images of the two displayed physical periods in the t-coordinates
(§3.1.3 [`sec:periodic-hmsos`]). -/
theorem diagonalPeriods_generators (n Θ₁ Θ₂ : ℕ+) :
    diagonalPeriods n Θ₁ Θ₂ (-1, 0) =
      (-((n : ℕ) : ℤ) - (Θ₁ : ℕ), -((Θ₁ : ℕ) : ℤ)) ∧
    diagonalPeriods n Θ₁ Θ₂ (0, -1) =
      (-((Θ₂ : ℕ) : ℤ), -((n : ℕ) : ℤ) - (Θ₂ : ℕ)) := by
  change diagProj (physicalPeriods n Θ₁ Θ₂ (-1, 0)) = _ ∧
    diagProj (physicalPeriods n Θ₁ Θ₂ (0, -1)) = _
  simp [physicalPeriods, diagProj]


/-- ΥΓ is exactly the image of the physical subgroup (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem diagonalLattice_eq_map (n Θ₁ Θ₂ : ℕ+) :
    diagonalLattice n Θ₁ Θ₂ = (physicalLattice n Θ₁ Θ₂).map diagonalProjection := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨physicalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩

/-- Diagonal projection is injective on Γ, using the injectivity theorem. -/
theorem diagonalProjection_injOn (n Θ₁ Θ₂ : ℕ+) :
    Set.InjOn diagonalProjection (physicalLattice n Θ₁ Θ₂) := by
  intro v hv w hw he
  have hmem := (physicalLattice n Θ₁ Θ₂).sub_mem hv hw
  have hzero : diagProj (v - w) = 0 := by
    change diagonalProjection (v - w) = 0
    rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp ((TiltedIsing.Impl.Lattice.upsilon_injective n Θ₁ Θ₂).1
    (v - w) ((mem_physicalLattice n Θ₁ Θ₂ _).mp hmem) hzero)

/-- Column magnetization along x₁ over a transverse square, §3.1.3 [`sec:periodic-hmsos`].
This is the existing charge, without assuming that the unsorted column is a graph. -/
noncomputable def sortingHeight (φ : ℤ × ℤ × ℤ → Bool) (v : HexCoord) : ℤ :=
  charge (fun z => φ (z, v.1, v.2))

/-- Physical periodicity with the displayed source signs, §3.1.3 [`sec:periodic-hmsos`]. -/
def IsPhysicalPeriodic (n Θ₁ Θ₂ : ℕ+) (φ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c : ℤ × ℤ × ℤ,
    φ (c.1 - (n : ℕ), c.2.1, c.2.2 + (Θ₁ : ℕ)) = φ c ∧
      φ (c.1, c.2.1 - (n : ℕ), c.2.2 + (Θ₂ : ℕ)) = φ c

/-- Charge offsets depend only on the two periods and the prescribed fiber ends;
no fixed finite cutoff is required (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem sortingHeight_periods_of_periodic (n Θ₁ Θ₂ : ℕ+)
    (φ : ℤ × ℤ × ℤ → Bool) (hφ : IsPhysicalPeriodic n Θ₁ Θ₂ φ)
    (he : HasFiberEnds 0 φ) (v : HexCoord) :
    sortingHeight φ (v + (0, ((Θ₁ : ℕ) : ℤ))) = sortingHeight φ v - (n : ℕ) ∧
    sortingHeight φ (v + (-((n : ℕ) : ℤ), ((Θ₂ : ℕ) : ℤ))) = sortingHeight φ v := by
  have hp₁ (z : ℤ) : φ (z, v.1, v.2 + (Θ₁ : ℕ)) = φ (z + (n : ℕ), v.1, v.2) := by
    simpa using (hφ (z+(n : ℕ), v.1, v.2)).1
  have hp₂ (z : ℤ) : φ (z, v.1 - (n : ℕ), v.2 + (Θ₂ : ℕ)) = φ (z, v.1, v.2) :=
    (hφ (z, v.1, v.2)).2
  constructor
  · have hs := charge_shift (fun z => φ (z, v.1, v.2)) (he (0,v.1,v.2)) (-((n : ℕ) : ℤ))
    simpa [sortingHeight, sub_neg_eq_add, hp₁, sub_eq_add_neg] using hs
  · simp only [sortingHeight, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg]
    congr 1
    exact funext hp₂

/-- A reference surface decreasing along the first coordinate is the graph of
its first-coordinate column magnetization (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem sortingHeight_graph (φ : ℤ × ℤ × ℤ → Bool) (he : HasFiberEnds 0 φ)
    (hmono : AntitoneIn 0 φ) (v : HexCoord) (z : ℤ) :
    φ (z,v.1,v.2) = decide (z < sortingHeight φ v) := by
  let ω := fiber 0 φ (0,v.1,v.2)
  have hω : HasEnds ω := he _
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using
      hmono (k,v.1,v.2))
  have h := congrFun (sorted_unique ω hω ω hω hanti rfl) z
  change φ (z,v.1,v.2) = decide (z < sortingHeight φ v) at h
  exact h

/-- The two charge offsets in the periodic HMSOS setting, §3.1.3 [`sec:periodic-hmsos`].
The slab membership supplies the prescribed fiber ends through the API. -/
theorem sortingHeight_periods (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : ℤ × ℤ × ℤ → Bool) (hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (v : HexCoord) :
    sortingHeight φ (v + (0, ((Θ₁ : ℕ) : ℤ))) = sortingHeight φ v - (n : ℕ) ∧
    sortingHeight φ (v + (-((n : ℕ) : ℤ), ((Θ₂ : ℕ) : ℤ))) = sortingHeight φ v := by
  have hp₁ (z : ℤ) : φ (z, v.1, v.2 + (Θ₁ : ℕ)) =
      φ (z + (n : ℕ), v.1, v.2) := by
    have h := (hφ.1 (z, v.1, v.2 + (Θ₁ : ℕ))).1
    simpa using h.symm
  have hp₂ (z : ℤ) : φ (z, v.1 - (n : ℕ), v.2 + (Θ₂ : ℕ)) =
      φ (z, v.1, v.2) := by
    have h := (hφ.1 (z, v.1 - (n : ℕ), v.2 + (Θ₂ : ℕ))).2
    simpa using h.symm
  constructor
  · have he := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ hφ 0 (0, v.1, v.2)
    have hs := charge_shift (fun z => φ (z, v.1, v.2)) he (-((n : ℕ) : ℤ))
    simpa [sortingHeight, sub_neg_eq_add, hp₁, sub_eq_add_neg] using hs
  · simp only [sortingHeight, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg]
    congr 1
    exact funext hp₂

end TiltedIsing.Impl.Lozenge

end
