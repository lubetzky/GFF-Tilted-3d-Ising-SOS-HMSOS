-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
public import TiltedIsing.Impl.RG.RouteBReferenceProfileFourier

/-! # Ordered scalar profile tests on the routed matching sum -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- With the actual ordered profiles, the scalar occurrence is the integral of its signed
routed matching sum on neutral source momenta. The supplied weight includes the common
physical area factor when the profiles come from a moving-period test. -/
theorem routeB_scalarProfileRead_eq_routedIntegral_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j n : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (d : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (Y : SelectedPlaneWords) (col : Fin (n+1) → Fin 3) (pin : Fin (n+1))
    (J : Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ)) (weight : ℂ)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d Y col i).variation]
    [IsFiniteMeasure (selectedPlaneOccurrenceRow d D g j Y col (.inr pin)).variation] :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i l := selectedPlaneDirections (d.legs i l)
    let V := selectedPlaneVertexInput d Y col
    let factor := selectedPlaneOccurrenceFactor d
    let ν := selectedPlaneOccurrenceRow d D g j Y col (.inr pin)
    let S (i : Fin (n+1)) := (𝓕⁻ (J i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let κ (p : Fin n → ReferenceSamplingPlane) :=
      Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    (∀ H : histories d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    weight * (∫ᵛ x, (∫ z : Plane, ∏ i, J i (z + physical D (x (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      weight * ∫ p : Fin n → ReferenceSamplingPlane, (∏ i, S i (η p i)) *
        (factor * (A.wickSign * ∑ σ,
          planeRoutedReadoutTerm D g j A d.pick 0 χ ψ dirs d.sourceSlots V (κ p) σ)) := by
  intro A χ ψ dirs V factor ν S η κ hInt
  apply congrArg (weight * ·)
  refine (packet9RouteB_planeProfilePairing_eq_neutralFourier D J ν).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hκ : ∑ i, κ p i = 0 := by
    simp [κ, η, Fintype.sum_sum_type, Fin.sum_univ_succ]
  exact congrArg ((∏ i, S i (η p i)) * ·)
    (packet9ReferenceOccurrenceFourier_of_historyIntegrability D g j hz d Y col (.inr pin)
      (κ p) hκ hInt)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
