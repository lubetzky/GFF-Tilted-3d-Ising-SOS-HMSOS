-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedContractedProfileRead
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfilePin
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The restored profile on the common scalar matching rows -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The restored scalar occurrence has the same single-colour profile product, neutral
source momenta and geometric area factor as the coupled physical matching read.
The restored convention contributes one minus sign per ordered source. -/
theorem routeB_testedPlaneOccurrence_eq_profileMatchingIntegral_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {n : ℕ}
    (d : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin (n+1) → Fin 3) (a : Fin (n+1) → EdgeSourceProfiles)
    (k : ℕ+) (pin : Fin (n+1)) :
    let A := selectedPlaneOccurrenceFamily d
    let J i := packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let κ (p : Fin n → ReferenceSamplingPlane) :=
      Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    let Q (p : Fin n → ReferenceSamplingPlane) :=
      ∏ i, (𝓕⁻ (J i) : 𝓢(ReferenceSamplingPlane, ℂ)) (η p i)
    let w := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      selectedPlaneOccurrenceFactor d * A.wickSign
    (∀ H : histories d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun v => selectedPlaneDirections ∘ d.legs v) H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d U col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    routeBTestedPlaneOccurrence D g j U a k (col, d) =
      (-1 : ℂ) ^ (n+1) * ∫ p : Fin n → ReferenceSamplingPlane, Q p * ∑ σ,
        w * planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d) (selectedPlaneDirections ∘ d.legs ·)
          d.sourceSlots (selectedPlaneVertexInput d U col) (κ p) σ := by
  intro A J η κ Q w hHist
  let area := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let (v : Fin (d.r+1)) : IsFiniteMeasure (selectedPlaneVertexInput d U col v).variation :=
    complexMeasure_isFiniteMeasure_variation _
  let : IsFiniteMeasure (selectedPlaneOccurrenceRow d D g j U col (.inr pin)).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hRead := routeB_scalarProfileRead_eq_routedIntegral_of_historyIntegrability
    D g j n hz d U col pin J area hHist
  rw [routeB_testedPlaneOccurrence_eq_of_sourcePin D g j U a k (col, d) pin]
  rw [mul_assoc]
  change (-1 : ℂ) ^ (n+1) * (area * _) = _
  rw [hRead]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [w, Q, κ, η, area, A, ← Finset.mul_sum]
  ring_nf <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
