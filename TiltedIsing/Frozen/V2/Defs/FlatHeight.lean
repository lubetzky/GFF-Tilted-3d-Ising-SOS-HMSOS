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

/-!
# `TiltedIsing.V2.flatHeight`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The height of the representative of the cube with lower corner `c` in the fundamental
cylinder `T_n × ℤ`, `T_n = ⟦1, n⟧²` (Definition 1.1 [`def:3dIsing`]): writing `c₁ = 1 + r₁ + k₁ n` and
`c₂ = 1 + r₂ + k₂ n` with `0 ≤ rᵢ < n`, the identification `σ(x) = σ(x + (n,0,-Θ₁)) =
σ(x + (0,n,-Θ₂))` carries `c` to `(1 + r₁, 1 + r₂, c₃ + k₁Θ₁ + k₂Θ₂)`. Integer `/` is
Euclidean division, which is floor division for the positive divisor `n`. -/
def flatHeight (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℤ :=
  c.2.2 + ((Θ₁ : ℕ) : ℤ) * ((c.1 - 1) / ((n : ℕ) : ℤ)) +
    ((Θ₂ : ℕ) : ℤ) * ((c.2.1 - 1) / ((n : ℕ) : ℤ))

end TiltedIsing.V2

end
