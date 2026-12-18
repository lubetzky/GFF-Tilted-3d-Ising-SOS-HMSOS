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
# `TiltedIsing.V2.PlanePattern`

Source: the paper, Definition 1.7 [`def:patterns`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical

/-- A pattern in `ℤ²` (Definition 1.7 [`def:patterns`]): a finite connected subset of a lozenge
tiling of the plane. The `RGPlanarPattern` (finite, triangle-connected, black-first) contained in the tiling of a monotone surface (`HmsosRgPlanarExtendable`; §1 [`sec:intro`] defines plane tilings as such projections). -/
abbrev PlanePattern := {P : RGPlanarPattern // HmsosRgPlanarExtendable P}

end TiltedIsing.V2

end
