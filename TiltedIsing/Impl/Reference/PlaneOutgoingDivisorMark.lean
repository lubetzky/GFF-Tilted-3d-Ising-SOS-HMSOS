-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.PlaneDivisorDifferenceMass
import Mathlib.Tactic

/-! # The outgoing field change in a single ordinary shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- With a fixed incoming family, changing the outgoing divisor multiplies
each ordinary carry or Wick row by the difference of inverse powers. The
contact rows already use receiving units and cancel at a common contact. -/
theorem nativePositionShellCoefficients_ordinary_outgoingDivisor_sub
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (d x y : ℂ) (U : NativePositionWords labels) (a : NativePositionWords contacts) :
    let L := nativePositionShellWordLabels labels contacts
    let row (ζ : ℂ) := nativePositionShellCoefficients labels contacts G T d ζ U a
    let raw := nativePositionShellCoefficients labels contacts G T d 1 U 0
    ∀ l, (row x 0 - row y 0) l =
      (x⁻¹ ^ (L.degree 0 l/2) - y⁻¹ ^ (L.degree 0 l/2)) • raw 0 l := by
  intro L row raw l
  have hLinear {E : Type} [MeasurableSpace E] (u v : ℂ) (μ : VectorMeasure E ℂ) :
      u • μ - v • μ = (u-v) • μ := by
    apply VectorMeasure.ext
    intro S _
    change u * μ S - v * μ S = (u-v) * μ S
    rw [sub_mul]
  cases l with
  | carry i b =>
    change row x 0 (.carry i b) - row y 0 (.carry i b) = _
    simp [row, raw, L, nativePositionShellCoefficients, nativePositionShellWordLabels]
    exact hLinear (E := (Fin (labels.degree 0 i) ⊕ Fin 0 → ℝ × ℝ))
      (x ^ (labels.degree 0 i/2))⁻¹ (y ^ (labels.degree 0 i/2))⁻¹ _
  | wick r p K hK b =>
    change row x 0 (.wick r p K hK b) - row y 0 (.wick r p K hK b) = _
    simp [row, raw, L, nativePositionShellCoefficients, nativePositionShellWordLabels,
      NativePositionRetainedSubset.trimmedCoefficient]
    exact hLinear (E := (Fin K.degree ⊕ Fin 0 → ℝ × ℝ))
      (x ^ (K.degree/2))⁻¹ (y ^ (K.degree/2))⁻¹ _
  | contact l =>
    change row x 0 (.contact l) - row y 0 (.contact l) = _
    simp [row, raw, nativePositionShellCoefficients]
    apply VectorMeasure.ext
    intro S _
    change a 0 l S - a 0 l S = _ * (0 : ℂ)
    simp

/-- The outgoing divisor mark is paid by the reserved degree weight on the
unnormalized carry and Wick families. This estimate keeps the signed change
of each row before taking its variation. -/
theorem nativePositionShellCoefficients_ordinary_outgoingDivisor_differenceMass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (d x y : ℂ) (U : NativePositionWords labels) (a : NativePositionWords contacts)
    (κ ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : ‖x⁻¹‖ ≤ 201/200) (hy' : ‖y⁻¹‖ ≤ 201/200) :
    let L := nativePositionShellWordLabels labels contacts
    let row (ζ : ℂ) := nativePositionShellCoefficients labels contacts G T d ζ U a
    let raw := nativePositionShellCoefficients labels contacts G T d 1 U 0
    let mass (width : ℝ) := nativeJetPlaneFamilyMass (L.degree 0) κ width R R (L.directions 0)
    mass ((24/25)*ρ) (row x 0 - row y 0) ≤ ENNReal.ofReal (51*‖x-y‖) * mass ρ (raw 0) := by
  intro L row raw mass
  have h := funext (nativePositionShellCoefficients_ordinary_outgoingDivisor_sub
    labels contacts G T d x y U a)
  change row x 0 - row y 0 =
    (fun l => (x⁻¹ ^ (L.degree 0 l/2) - y⁻¹ ^ (L.degree 0 l/2)) • raw 0 l) at h
  rw [h]
  exact nativePositionPlane_divisorDifference_familyMass_le (L.degree 0) (L.even 0) (L.directions 0)
    κ ρ R hρ hR x y hx hy hx' hy' (raw 0)

end TiltedIsing.Impl.Reference.Packet7R1
