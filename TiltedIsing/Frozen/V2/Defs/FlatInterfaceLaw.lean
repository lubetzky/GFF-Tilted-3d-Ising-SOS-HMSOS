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
# `TiltedIsing.V2.flatInterfaceLaw`

Source: the paper, Definition 1.2 [`def:interface-model`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The rooted column height law of the Ising Interface model with flat walls at finite height
`M` (`def:interface-model`, §1 [`sec:intro`]): bubble-free configurations, the Ising energy, the
observable `x ↦ 𝔥(x) - 𝔥(0)` of `def:height-function-in-models`. -/
noncomputable def flatInterfaceLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Measure (ℤ × ℤ → ℤ) :=
  gibbsLaw {σ ∈ flatConfigs n Θ₁ Θ₂ M | IsBubbleFree n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) σ.1}
    (fun σ ↦ (isingEnergy n σ.1 : ℝ))
    (fun σ x ↦ columnHeight σ.1 x - columnHeight σ.1 (0, 0)) β

end TiltedIsing.V2

end
