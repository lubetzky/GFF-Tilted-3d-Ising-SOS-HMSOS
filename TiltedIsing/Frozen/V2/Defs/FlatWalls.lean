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
public import TiltedIsing.Frozen.V2.Defs.FlatHeight

/-!
# `TiltedIsing.V2.FlatWalls`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- Flat floor and ceiling at height `M` (Definition 1.1 [`def:3dIsing`]): the cubes whose representative in
`T_n × ℤ` lies below `-M` are `+1`, those at height `≥ M` are `-1`; the free cubes are those of
`T_n × ⟦-M, M-1⟧`. -/
def FlatWalls (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c : ℤ × ℤ × ℤ, (flatHeight n Θ₁ Θ₂ c < -(M : ℤ) → σ c = true) ∧
    ((M : ℤ) ≤ flatHeight n Θ₁ Θ₂ c → σ c = false)

end TiltedIsing.V2

end
