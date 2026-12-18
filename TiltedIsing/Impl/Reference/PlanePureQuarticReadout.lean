-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalQuartic

/-! # Raw quartic readout of the pure C.3 position track -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The pure plane rows yield the unrescaled quartic in the prescribed
reference increment. The contact uses the outgoing divisor one. -/
theorem nativePositionPureShellTaylorContact_eq_prescribedQuartic_of_symbolInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g) j
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let q : Fin (j+1) → ℂ := fun k => packet7C3ComplexQuartic D k.val g
    let z : Fin (j+1) → ℂ := fun k => nativeStepRatio D g k.val
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    (∀ l, IsFiniteMeasure (F l).variation) →
    PlaneLeafSymbolInv D deg col dirs F j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0 (.inr nativePositionLocalQuarticColors) =
      criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix q)
        (criticalExtendComplexPrefix z) j := by
  intro base labels U deg col dirs F q z K hFinite hInv
  letI : ∀ l, IsFiniteMeasure (F l).variation := hFinite
  letI : Countable ((nativePositionTrackLabels base j).1 0) :=
    nativePositionOrdinaryTrackLabels_countable j 0
  let s := infraredScale D.shell (j+1)
  let C : ℂ := ((packet7C3Parameters D).sqrtDisc : ℂ)^2
  have hC : C ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (packet7C3Parameters D).sqrtDisc_pos.ne')
  have h := planeQuarticContact_hasSum_of_symbolInv D deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) K j s hInv
  have h' := (h.mul_left C⁻¹).congr_fun (fun l => show
      nativePositionContactAmplitude (m := 0) (nativePositionOrdinaryUntrimmedTrim labels l)
        nativePositionTrimGeometryP (col l) 1 (F l) (.inr nativePositionLocalQuarticColors) =
      C⁻¹ * (C * _) by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul])
  rw [nativePositionShellTaylorContacts_eq_of_untrimmedHasSum labels D g j U
    (.inr nativePositionLocalQuarticColors) (nativeDivisor D g j) _ h']
  change C * (C⁻¹ * (K.localReadout s).quartic) = _
  rw [← mul_assoc, mul_inv_cancel₀ hC, one_mul]
  rw [criticalComplexPrescribedQuartic, sourceRGAction_localPart_mk]

end TiltedIsing.Impl.Reference.Packet7R1
