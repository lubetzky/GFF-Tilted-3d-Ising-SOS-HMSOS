-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
public import TiltedIsing.Impl.Reference.PlaneTrimEngineering

/-! # Signed dyadic transport of the carry rows -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory

/-- At the same divisors, the signed carry row in the graded shell
commutes with the engineering change of units on its input. -/
theorem nativePositionShellCoefficients_carry_half_engineering
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (G G' : NativePositionShellGeometry)
    (incoming outgoing : ℂ) (U : NativePositionWords labels)
    (localRows localRows' : NativePositionWords contacts)
    {m : Fin 2} (i : I m) (b : (nativePositionCarryTrim labels i).Branch) :
    let f := labels.degree m i
    let X := (Fin f ⊕ Fin m.val) → ℝ × ℝ
    let d := if m = 0 then (1 : ℂ) else incoming⁻¹
    let W := d^(f/2) • U m i
    ∀ [IsFiniteMeasure W.variation],
    (∀ (pin : Fin f ⊕ Fin m.val) (i : Fin f) (a : Fin 2),
      Integrable (fun x : X => nativePositionQuadraticComponent (x (.inl i) - x pin) a)
        W.variation) →
    (∀ (pin : Fin f ⊕ Fin m.val) (i : Fin f) (a c : Fin 2),
      Integrable (fun x : X => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) c) W.variation) →
    nativePositionPlaneWords_half (nativePositionShellWordLabels labels contacts)
      (nativePositionShellCoefficients labels contacts G' nativePositionTrimGeometryP
        incoming outgoing U localRows') m (.carry i b) =
    nativePositionShellCoefficients labels contacts G nativePositionTrimGeometryP incoming outgoing
      (nativePositionPlaneWords_half labels U) localRows m (.carry i b) := by
  intro f X d W _ hLin hQuad
  let ζ := if m = 0 then outgoing else (1 : ℂ)
  let trim := nativePositionCarryTrim labels i
  let half (x : X) := (1/2 : ℝ) • x
  let weight (k : ℕ) := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(k+m.val) / (1/2 : ℝ)^2
  change weight (ordinaryJetOrder (trim.directions b)) •
      (ζ⁻¹^(f/2) • trim.measure nativePositionTrimGeometryP W b).map half =
    ζ⁻¹^(f/2) • trim.measure nativePositionTrimGeometryP
      (d^(f/2) • (weight (ordinaryJetOrder (labels.directions m i)) • (U m i).map half)) b
  rw [VectorMeasure.map_smul, smul_comm (weight (ordinaryJetOrder (trim.directions b))),
    smul_comm (d^(f/2))]
  have h := (trim.measure_half_engineering W hLin hQuad b).symm
  change weight (ordinaryJetOrder (trim.directions b)) •
      (trim.measure nativePositionTrimGeometryP W b).map half =
    trim.measure nativePositionTrimGeometryP
      (weight (ordinaryJetOrder (labels.directions m i)) • W.map half) b at h
  have hInput : W.map half = d^(f/2) • (U m i).map half := VectorMeasure.map_smul _
  rw [hInput] at h
  exact congrArg (fun V : VectorMeasure X ℂ => ζ⁻¹^(f/2) • V) h

end TiltedIsing.Impl.Reference.Packet7R1
