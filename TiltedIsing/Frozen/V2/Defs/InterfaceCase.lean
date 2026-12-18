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
public import TiltedIsing.Frozen.V2.Defs.RootStationary
public import TiltedIsing.Frozen.V2.Defs.FlatInterfaceLaw
public import TiltedIsing.Frozen.V2.Defs.LocalGffLimit

/-!
# `TiltedIsing.V2.InterfaceCase`

Source: the paper, Theorem 1 and Definition 1.2 [`def:interface-model`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- Ising Interface case of Theorem 1: one limit for every finite cutoff sequence with
`M_n / n² → ∞` and for `M = ∞` (`def:interface-model`); the `M = ∞` law is `interfaceRootedHeightLaw` (periodic bubble-free interfaces in some tilted slab, rooted by
`columnHeight σ (0,0) = 0`). -/
def InterfaceCase (β θ₁ θ₂ : ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
    RootStationary μ ∧
    (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
    (∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      HasGFFScalingLimit μ s L ∧ LocalGffLimit μ s L) ∧
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      (∀ M : ℕ+ → ℕ, Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
        ConvergesLocally (fun n ↦ flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n))
          (μ : Measure (ℤ × ℤ → ℤ))) ∧
      ConvergesLocally (fun n ↦ TiltedIsing.Impl.Transfer.interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2)
        (μ : Measure (ℤ × ℤ → ℤ))

end TiltedIsing.V2

end
