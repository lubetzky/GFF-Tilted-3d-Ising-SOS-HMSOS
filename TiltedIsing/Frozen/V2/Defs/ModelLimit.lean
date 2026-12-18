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
public import TiltedIsing.Frozen.V2.Defs.LocalGffLimit

/-!
# `TiltedIsing.V2.ModelLimit`

Source: the paper, Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The conclusion of Theorem 1 for one model at fixed `β` and slope, whose finite-volume laws
are `law Θ n` along a winding sequence `Θ`: one limit law of the heights, the same for every
admissible winding sequence, whose gradients are translation invariant in law (`RootStationary`:
every finite joint law of height increments is invariant under lattice translations, as in
Theorem 1 [`thm:gff-limits`], item (i)), with integrable heights, a GFF scaling limit
`s · GFF ∘ L` jointly on test functions and in `H^{-s}_loc` modulo constants for every
`s > 0` (`LocalGffLimit`, item 4; §1 [`sec:intro`]). -/
def ModelLimit (θ₁ θ₂ : ℝ) (law : (ℕ+ → ℕ+ × ℕ+) → ℕ+ → Measure (ℤ × ℤ → ℤ)) : Prop :=
  ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
    RootStationary μ ∧
    (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
    (∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      HasGFFScalingLimit μ s L ∧ LocalGffLimit μ s L) ∧
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ConvergesLocally (law Θ) (μ : Measure (ℤ × ℤ → ℤ))

end TiltedIsing.V2

end
