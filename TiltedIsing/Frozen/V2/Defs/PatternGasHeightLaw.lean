-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
module

public import Mathlib.Data.PNat.Basic
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HmsosLaw
public import TiltedIsing.Frozen.Defs.SosLaw
public import TiltedIsing.Frozen.Defs.InterfaceLaw
public import TiltedIsing.Frozen.Defs.IsingLaw
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.HmsosRgTorusShape
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Lozenge.TorusSectors
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferFields
public import TiltedIsing.Impl.Probability.SeparatedIncrementVariance
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients
public import TiltedIsing.Impl.RG.TorusFirstStepPatternSystole
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Frozen.V2.Defs.PatternGasWeight

/-!
# `TiltedIsing.V2.patternGasHeightLaw`

Source: the paper, eq. (1.4) [`eq:pattern-gas`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical

/-- The law `μ_n` of `eq:pattern-gas`, observed through the rooted height of the tiling. -/
noncomputable def patternGasHeightLaw (c : GasCoeff) (n Θ₁ Θ₂ : ℕ+) :
    Measure (ℤ × ℤ → ℤ) :=
  (∑' M, patternGasWeight c n Θ₁ Θ₂ M)⁻¹ •
    Measure.sum (fun M ↦ patternGasWeight c n Θ₁ Θ₂ M •
      Measure.dirac (rgTorusPerfectMatchingRootedHeight M (by
        intro v
        have h := quotientNeighbor_injective_positive n Θ₁ Θ₂
        have hL : rgPeriodLattice (hmsosRgTorusShape n Θ₁ Θ₂).basis = diagonalLattice n Θ₁ Θ₂ :=
          hmsosRgPeriodBasis_lattice n Θ₁ Θ₂
        rw [← hL] at h
        exact h v)))

end TiltedIsing.V2

end
