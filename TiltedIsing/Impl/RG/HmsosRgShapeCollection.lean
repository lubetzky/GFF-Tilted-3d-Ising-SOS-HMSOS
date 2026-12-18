-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgBoundedShape

/-! # The allowed HMSOS torus collection

Definition 4.3 [`def:rg-admissible`]. Membership records the physical periods,
the fixed compact slope range and the volume threshold. Extracting the
periods changes neither the scale nor the period lattice.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- Physical periods in the compact slope range, above the fixed chart threshold. -/
def hmsosRgDiagonalTori (K : Set (ℝ × ℝ)) : Set (ℕ+ × ℕ+ × ℕ+) :=
  {p | 1000 ≤ (p.1 : ℕ) ∧
    (((p.2.1 : ℕ) : ℝ)/(p.1 : ℕ),((p.2.2 : ℕ) : ℝ)/(p.1 : ℕ)) ∈ K}

/-- The actual generic tori on which this HMSOS family is defined. -/
def hmsosRgTori (K : Set (ℝ × ℝ)) : Set RGTorusShape :=
  {T | ∃ p ∈ hmsosRgDiagonalTori K, T = hmsosRgTorusShape p.1 p.2.1 p.2.2}

/-- Choose only the presentation periods of an already allowed torus. -/
def hmsosRgShapePeriods {K : Set (ℝ × ℝ)} (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) : ℕ+ × ℕ+ × ℕ+ := Classical.choose hT

theorem hmsosRgShapePeriods_spec {K : Set (ℝ × ℝ)} (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) :
    hmsosRgShapePeriods T hT ∈ hmsosRgDiagonalTori K ∧
      T = hmsosRgTorusShape (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2 :=
  Classical.choose_spec hT

/-- The extracted physical n is the generic scale. -/
theorem hmsosRgShapePeriods_scale {K : Set (ℝ × ℝ)} (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) : T.scale = (hmsosRgShapePeriods T hT).1 := by
  exact congrArg RGTorusShape.scale (hmsosRgShapePeriods_spec T hT).2

/-- The extracted physical lattice is the generic period subgroup. -/
theorem hmsosRgShapePeriods_lattice {K : Set (ℝ × ℝ)} (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) :
    rgPeriodLattice T.basis = diagonalLattice (hmsosRgShapePeriods T hT).1
      (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2 := by
  have heq := congrArg RGTorusShape.basis (hmsosRgShapePeriods_spec T hT).2
  exact (congrArg rgPeriodLattice heq).trans
    (hmsosRgPeriodBasis_lattice (hmsosRgShapePeriods T hT).1
      (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2)

/-- The allowed collection contains every diagonal torus under consideration. -/
theorem hmsosRgTori_contains_diagonal (K : Set (ℝ × ℝ))
    (p : ℕ+ × ℕ+ × ℕ+) (hp : p ∈ hmsosRgDiagonalTori K) :
    ∃ T ∈ hmsosRgTori K, T.scale = p.1 ∧
      rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2 :=
  ⟨hmsosRgTorusShape p.1 p.2.1 p.2.2,⟨p,hp,rfl⟩,rfl,hmsosRgPeriodBasis_lattice _ _ _⟩

/-- The collection has one shape bound chosen before every allowed torus. -/
theorem hmsosRgTori_bounded (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ hmsosRgTori K, rgTorusShapeNorm T ≤ C := by
  obtain ⟨C,hC,hbound⟩ := hmsosRgTorusShape_bounded K hK
  refine ⟨C,hC,?_⟩
  rintro T ⟨p,hp,rfl⟩
  exact hbound p.1 p.2.1 p.2.2 hp.2

end
end TiltedIsing.Impl.RG
