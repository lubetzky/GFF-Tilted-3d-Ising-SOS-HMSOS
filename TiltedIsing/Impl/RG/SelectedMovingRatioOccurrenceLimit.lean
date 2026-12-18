-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioHistoryLimit
import all TiltedIsing.Impl.RG.SelectedScalarOccurrenceVertices

/-! # Ordered exterior occurrence limits on the physical period -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1
open PlaneContract

/-- The physical-period occurrence with the cutoff-limit incoming ratio
converges to the same indexed, signed plane occurrence at the native ratio.
The two ordered source slots and the anchor are shared. -/
theorem selectedP180Occurrence_variation_tendsto_of_incoming_and_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (z : ℝ → ℂ) (hz₀ : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ < 1/4)
    (hz : Tendsto z atTop (𝓝 (nativeStepRatio (packet7C3SelectedChart P i) g j)))
    (U : ℝ → SelectedPlaneWords) (V : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (o : SelectedP180ShapeHistory)
    [∀ L k, IsFiniteMeasure (selectedPlaneVertexInput o.1 (U L) col k).variation]
    [∀ k, IsFiniteMeasure (selectedPlaneVertexInput o.1 V col k).variation]
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (ε : ℝ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0)) :
    let D := packet7C3SelectedChart P i
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D / 2 * L
    (∀ k, (∫⁻ y, referencePlanar_steinerWeight 0 (R • y)
      ∂(selectedPlaneVertexInput o.1 V col k).variation) < ⊤) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∀ k, let w y := referenceUV_torusSteinerWeight (R * T L) 0 (R • y)
      let u := selectedPlaneVertexInput o.1 (U L) col k
      let v := selectedPlaneVertexInput o.1 V col k
      (∫⁻ y, w y ∂v.variation) ≤ M ∧ (∫⁻ y, w y ∂u.variation) ≤ M ∧
      (∫⁻ y, w y ∂(u - v).variation) ≤ ε L) →
    Tendsto (fun L : ℝ =>
      let μ := if hL : 0 < L then
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L) j L)
          (selectedPlaneOccurrenceFamily o.1) o.1.pick o.2 0
          (selectedPlaneBlackColour o.1) (selectedPlaneWhiteColour o.1)
          (fun k a => selectedPlaneDirections (o.1.legs k a)) o.1.sourceSlots (.inr 1)
          (fun k => selectedPlaneVertexInput o.1 (U L) col k) (selectedPlaneOccurrenceFactor o.1)
        else 0
      (μ - selectedP180PlaneOccurrenceTerm D g j V col (.inr 1) o).variation Set.univ)
      atTop (𝓝 0) := by
  intro D R T hPlane hIncoming
  let d := o.1
  have hDirs (k : Fin (d.r+1)) (l : Fin (d.fields k)) :
      (selectedPlaneDirections (d.legs k l)).length ≤ 2 := by
    simpa only [selectedPlaneDirections, List.length_append, List.length_replicate,
      Fin.sum_univ_two] using (d.legs k l).2.property
  have hSlots (k : Fin (d.r+1)) : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨Sum.inl ⟨0, d.fields_positive k⟩⟩
  exact packet8_selectedTwoSourceHistory_variation_tendsto_of_incoming_and_ratio P i j
    z (nativeStepRatio D g j) hz₀ hz (selectedPlaneOccurrenceFamily d) d.pick
    (scalarOccurrence_blackVertex d) (scalarOccurrence_whiteVertex d) o.2 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun k l => selectedPlaneDirections (d.legs k l)) hDirs d.sourceSlots hSlots
    (selectedPlaneVertexInput d V col) (selectedPlaneOccurrenceFactor d) d.fields_even
    (fun L => selectedPlaneVertexInput d (U L) col) M hM ε hε hPlane hIncoming

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
