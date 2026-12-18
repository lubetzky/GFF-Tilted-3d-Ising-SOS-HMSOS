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
# `TiltedIsing.V2.ColdUniform`

Source: the paper, Theorem 1 [`thm:gff-limits`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The common cold threshold of Theorem 1 (Theorem 1 [`thm:gff-limits`]): for every `0 < δ < 1` there is
`β₀` such that `P β θ₁ θ₂` holds for all `β ≥ β₀` and all `θ₁, θ₂ ∈ [δ, δ⁻¹]`. -/
def ColdUniform (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
    ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Icc δ δ⁻¹ → θ₂ ∈ Set.Icc δ δ⁻¹ → P β θ₁ θ₂

end TiltedIsing.V2

end
