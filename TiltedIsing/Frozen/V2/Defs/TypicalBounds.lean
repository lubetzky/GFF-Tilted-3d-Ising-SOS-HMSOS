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
public import TiltedIsing.Frozen.V2.Defs.PlanePattern

/-!
# `TiltedIsing.V2.TypicalBounds`

Source: the paper, Theorem 2 [`thm:rg-typical`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical

/-- The hypotheses of Theorem 2 (Theorem 2 [`thm:rg-typical`]): for every `β > 0`, nonnegative
translation-invariant coefficients with nonnegative thin and fat bounds. Each clause is stated
in the vocabulary of the matching `RGAdmissible` field, so that the proof is the construction of
the proof of Theorem 2 [`thm:rg-typical`] followed by `thm:coefficient-rg`. Fatness is `IsFatSupportPattern` (field
`planar_fat_shape`), i.e. the area form `Lozenge.IsFat` of the covered region, which is the
form the manuscript's proof uses (§3.1.2 [`sec:fattening`]); §3.1.2 [`sec:fattening`] notes that the triangle form of
`def:patterns` implies it, so this hypothesis is weaker than the literal one. The rooted count
is `rgPlanarRootedPatterns` (field `planar_fat_root_count`), with finiteness kept explicit. -/
def TypicalBounds (c₀ : ℝ) (ε R : ℝ → ℝ) (c : ℝ → PlanePattern → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β →
    (∀ P, 0 ≤ c β P) ∧
    (∀ P Q : PlanePattern, rgPlanarTranslationRelated P.1 Q.1 → c β P = c β Q) ∧
    ∃ qt qf : PlanePattern → ℝ,
      (∀ P, 0 ≤ qt P ∧ 0 ≤ qf P) ∧
      (∀ P, c β P ≤ qt P + qf P ∧
        qt P ≤ Real.exp (-c₀ * β ^ (2 / 5 : ℝ) * rgPlanarPatternSize P.1) ∧
        qf P ≤ Real.exp (ε β * rgPlanarPatternSize P.1)) ∧
      (∀ P, 0 < qf P →
        c₀ * Real.sqrt β ≤ rgPlanarPatternSize P.1 ∧
        ∃ (hε : 0 < ε β) (hR : 0 < R β),
          IsFatSupportPattern ⟨ε β, hε⟩ ⟨R β, hR⟩ P.1.1) ∧
      ∀ (v : HexVertex) (m : ℕ),
        let S := rgPlanarRootedPatterns v m
          (fun Q ↦ ∃ h : HmsosRgPlanarExtendable Q, 0 < qf ⟨Q, h⟩)
        S.Finite ∧ (S.ncard : ℝ) ≤ Real.exp (ε β * m)

end TiltedIsing.V2

end
