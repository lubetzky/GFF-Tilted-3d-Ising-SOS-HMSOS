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
public import TiltedIsing.Frozen.V2.Defs.GasCoeff
public import TiltedIsing.Frozen.V2.Defs.IsContractible
public import TiltedIsing.Frozen.V2.Defs.PlaneCoefficient

/-!
# `TiltedIsing.V2.torusCoefficient`

Source: the paper, Theorem 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical

/-- The torus coefficient (§1 [`sec:intro`]): the plane coefficient of a lift `P̃` for a contractible
torus pattern, and `0` otherwise. `P̃` is any connected plane pattern that `torusFirstStepPlanarPatternProjection` carries bijectively onto `P`; for contractible `P` these
are exactly the components of the preimage, and any two differ by a period, so translation
invariance makes the value independent of the choice. -/
noncomputable def torusCoefficient (c : GasCoeff) (T : RGTorusShape)
    (P : RGTorusPattern T) : ℝ :=
  if h : IsContractible T P ∧
      ∃ Q : RGPlanarPattern, torusFirstStepPlanarPatternProjection T Q = some P then
    planeCoefficient c.1 (Classical.choose h.2) else 0

end TiltedIsing.V2

end
