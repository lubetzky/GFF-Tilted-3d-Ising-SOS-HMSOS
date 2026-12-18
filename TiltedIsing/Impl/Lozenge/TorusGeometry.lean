-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSetting
public import TiltedIsing.Impl.Lozenge.TorusGraph

/-!
# Flat balls and fat sets on the continuous tiling torus

The continuous quotient realizes the same periods as the discrete triangle
quotient. The ball is defined by the usual covering-plane formula: two classes
are within radius `r` if some representatives have covering-plane distance
less than `r`. Source: §3.1.2 [`sec:fattening`]; §3.1.3 [`sec:periodic-hmsos`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Inclusion of the integer diagonal chart into its real chart. -/
def realHexHom : HexCoord →+ DiagonalPoint where
  toFun := realHex
  map_zero' := by simp [realHex]
  map_add' p q := by ext <;> simp [realHex]

/-- The continuous diagonal torus with the physical integer periods,
§3.1.3 [`sec:periodic-hmsos`]. Taking the image subgroup does not replace it by its real span. -/
abbrev FlatDiagonalTorus (n Θ₁ Θ₂ : ℕ+) :=
  DiagonalPoint ⧸ (diagonalLattice n Θ₁ Θ₂).map realHexHom

/-- Projection from the continuous diagonal cover. -/
def flatTorusProjection (n Θ₁ Θ₂ : ℕ+) : DiagonalPoint → FlatDiagonalTorus n Θ₁ Θ₂ :=
  QuotientAddGroup.mk

/-- An open ball for the flat quotient metric, including balls which cross the
boundary of a chosen fundamental domain (§3.1.2 [`sec:fattening`]). -/
def flatTorusBall (n Θ₁ Θ₂ : ℕ+) (center : FlatDiagonalTorus n Θ₁ Θ₂)
    (r : ℝ) : Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  {v | ∃ p q : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ p = v ∧
    flatTorusProjection n Θ₁ Θ₂ q = center ∧ periodDistance true p q < r}

/-- A union of flat radius-`r` balls, with arbitrary center set. -/
def flatTorusBallUnion (n Θ₁ Θ₂ : ℕ+)
    (centers : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (r : ℝ) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  ⋃ c ∈ centers, flatTorusBall n Θ₁ Θ₂ c r

/-- Area on the flat quotient is the diagonal area in one fundamental
parallelogram. Its boundary has planar area zero, so the closed-domain convention
does not duplicate positive area (§3.1.2 [`sec:fattening`]; §3.1.3 [`sec:periodic-hmsos`]). -/
noncomputable def flatTorusArea (n Θ₁ Θ₂ : ℕ+)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) : ENNReal :=
  diagonalArea (periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1,0))
    (diagonalPeriods n Θ₁ Θ₂ (0,1)) ∩ (flatTorusProjection n Θ₁ Θ₂) ⁻¹' W)

/-- §3.1.2 [`sec:fattening`], torus clause, §3.1.2 [`sec:fattening`]: a region consists of a union of
flat radius-`r` balls and a remainder of area at most `ε` times its total area.
There is no restriction to contractible regions or balls. -/
def IsFatTorus (n Θ₁ Θ₂ : ℕ+) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (ε r : {x : ℝ // 0 < x}) : Prop :=
  ∃ Wf Wboundary : Set (FlatDiagonalTorus n Θ₁ Θ₂),
    W = Wf ∪ Wboundary ∧
      (∃ centers : Set (FlatDiagonalTorus n Θ₁ Θ₂),
        Wf = flatTorusBallUnion n Θ₁ Θ₂ centers r.val) ∧
      flatTorusArea n Θ₁ Θ₂ Wboundary ≤ ENNReal.ofReal ε.val * flatTorusArea n Θ₁ Θ₂ W

/-- Region covered by quotient lozenges, computed from all planar lifts so it is
independent of a cut or a chosen representative (§3.1.2 [`sec:fattening`]). -/
def torusCoveredRegion (n Θ₁ Θ₂ : ℕ+)
    (P : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  {x | ∃ v w : HexVertex, honeycomb.Adj v w ∧
    s(quotientHex (diagonalLattice n Θ₁ Θ₂) v,
      quotientHex (diagonalLattice n Θ₁ Θ₂) w) ∈ P ∧
    x ∈ flatTorusProjection n Θ₁ Θ₂ '' lozengeRegion (v,w)}

/-- Fatness of a quotient pattern means fatness of its covered region,
including noncontractible patterns (§3.1.2 [`sec:fattening`]). -/
def IsFatTorusPattern (n Θ₁ Θ₂ : ℕ+)
    (P : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (ε r : {x : ℝ // 0 < x}) : Prop :=
  IsFatTorus n Θ₁ Θ₂ (torusCoveredRegion n Θ₁ Θ₂ P) ε r

end TiltedIsing.Impl.Lozenge

end
