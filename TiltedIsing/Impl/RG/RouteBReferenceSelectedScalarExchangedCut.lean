-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import all TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
import TiltedIsing.Impl.Reference.PlaneLatticeReadout

/-! # Fast colour exchange in a scalar occurrence read -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The zero-exterior occurrence test has the exchanged Wick orientation
with its two fast blocks interchanged and its source test held fixed. -/
theorem routeB_vacuumFourier_at_exchanged_cut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin 0 ⊕ Fin m)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation]
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (hint : routeBReceiverHistoryIntegrable D g j U d col) :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i k := selectedPlaneDirections (d.legs i k)
    let V := selectedPlaneVertexInput d U col
    let factor := selectedPlaneOccurrenceFactor d
    (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j U col anchor]) =
      factor * ((exchangedFamily A).wickSign * ∑ σ, planeRoutedReadoutTerm D g j
        (exchangedFamily A) (exchangedPick d.pick) 0 ψ χ dirs d.sourceSlots V κ σ) := by
  intro A χ ψ dirs V factor
  obtain ⟨hb,hw⟩ := packet9_occurrence_vertices d
  exact planeHistoryRowSum_fourier_readout_exchanged D g j hz A d.pick 0
    (fun k => (hb k).symm) (fun k => (hw k).symm) χ ψ dirs d.sourceSlots anchor V factor
    (fun H => by simpa only [one_mul] using hint H) κ hκ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
