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
public import TiltedIsing.Frozen.V2.Defs.FlatConfigs

/-!
# `TiltedIsing.V2.flatIsingLaw`

Source: the paper, Definition 1.1 [`def:3dIsing`], eq. (1.2) [`eq:ising-height-cutoff`], Definition 2.16 [`def:ising-erasure`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The law of the rooted height of the erased interface in the 3D Ising model with flat walls
at `M_n = ⌈e^{n²}⌉` (`def:3dIsing`, `eq:ising-height-cutoff`, `def:height-function-in-models`,
`def:ising-erasure`). -/
noncomputable def flatIsingLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  gibbsLaw (flatConfigs n Θ₁ Θ₂ ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊)
    (fun σ ↦ (isingEnergy n σ.1 : ℝ))
    (fun σ x ↦ columnHeight (isingErasure n Θ₁ Θ₂ _ σ) x -
      columnHeight (isingErasure n Θ₁ Θ₂ _ σ) (0, 0)) β

end TiltedIsing.V2

end
