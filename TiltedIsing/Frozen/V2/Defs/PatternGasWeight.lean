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
public import TiltedIsing.Frozen.V2.Defs.TorusCoefficient

/-!
# `TiltedIsing.V2.patternGasWeight`

Source: the paper, eq. (1.4) [`eq:pattern-gas`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical

/-- The pattern-gas weight `F_β(φ)` of `eq:pattern-gas` on the diagonal torus
`𝒯_n = ℤ²/ΥΓ` (periods `(n,0,-Θ₁)`, `(0,n,-Θ₂)`), restricted to tilings with
`nΘ₁, nΘ₂, n²` lozenges of the three orientations: the sum over unordered collections of
pairwise disjoint patterns contained in `φ`, including the empty one, of the product of the
torus coefficients. -/
noncomputable def patternGasWeight (c : GasCoeff) (n Θ₁ Θ₂ : ℕ+)
    (M : RGTorusPerfectEdgeMatching (hmsosRgTorusShape n Θ₁ Θ₂)) : ℝ≥0∞ :=
  if rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂ then
    ENNReal.ofReal (rgTorusPatternCompletion
      (torusCoefficient c (hmsosRgTorusShape n Θ₁ Θ₂)) M.1)
  else 0

end TiltedIsing.V2

end
