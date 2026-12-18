-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOutgoingDivisorMark
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Ordinary row mass before the outgoing division -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- For a shell with zero contact rows, recovering the undivided ordinary
carry and Wick rows from the divided family spends the degree reserve
for multiplication by the nonzero outgoing divisor. -/
theorem nativePositionShellCoefficients_ordinary_rawMass_le_of_degreeReserve
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (incoming ζ : ℂ) (hζ : ζ ≠ 0) (U : NativePositionWords labels)
    (κ A ρ R : ℝ) (hA : 0 ≤ A) (hR : 0 < R) (hReserve : A * Real.sqrt ‖ζ‖ ≤ ρ) :
    let B := nativePositionShellWordLabels labels contacts
    let rows (a : ℂ) := nativePositionShellCoefficients labels contacts G T incoming a U 0
    let mass (width : ℝ) := nativeJetPlaneFamilyMass (B.degree 0) κ width R R (B.directions 0)
    mass A (rows 1 0) ≤ mass ρ (rows ζ 0) := by
  intro B rows mass
  have hRow (l : NativePositionShellLabel labels (C := C) 0) :
      rows 1 0 l = ζ^(B.degree 0 l/2) • rows ζ 0 l := by
    let k := B.degree 0 l/2
    let μ := rows 1 0 l
    let ν := rows ζ 0 l
    have hDiff := nativePositionShellCoefficients_ordinary_outgoingDivisor_sub
      labels contacts G T incoming ζ 1 U 0 l
    apply VectorMeasure.ext
    intro S _
    have h := congrArg (fun η : VectorMeasure ((Fin (B.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ => η S) hDiff
    change ν S - μ S = (ζ⁻¹^k - ((1 : ℂ)⁻¹)^k) * μ S at h
    simp only [inv_one, one_pow, sub_mul, one_mul, sub_left_inj] at h
    change μ S = ζ^k * ν S
    rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, one_mul]
  have hFamily := funext hRow
  change rows 1 0 = (fun l => ζ^(B.degree 0 l/2) • rows ζ 0 l) at hFamily
  rw [hFamily]
  exact nativePositionPlane_smul_familyMass_le B 0 κ A ρ R hA hR ζ hReserve (rows ζ)

end TiltedIsing.Impl.Reference.Packet7R1
