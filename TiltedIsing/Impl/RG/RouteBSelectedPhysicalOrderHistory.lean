-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersOnShortLag
public import TiltedIsing.Impl.RG.RouteBReferenceHistoryIntegrability
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone

/-! # Placed-history integrability on the chosen physical logarithmic orders -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Each scalar shape has integrable placement densities on the same plane
words that give the physical UV-first orders. All ordered chirality
choices use the same word mass, including at source-free vertices. -/
theorem routeB_physicalOrderHistory_integrable_of_planeWordMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneWordMassOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j n : ℕ) (pin : Fin (n+1))
    (shape : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let D := packet7C3SelectedChart P i
    let Y := (hPhysical i g hg j (n+1) (Nat.succ_pos n)).choose_spec.choose
    let A := selectedPlaneOccurrenceFamily shape
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ ω (H : histories shape),
      Integrable (fun y : PlacedBlocks shape.fields shape.sources ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor shape *
          planeHistoryDensityAt D g j A shape.pick
            (selectedPlaneBlackColour shape) (selectedPlaneWhiteColour shape)
            (fun v l => selectedPlaneDirections (shape.legs v l)) H.1.val H.2.val
            (nativePositionHistoryPlacement A shape.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct
          (selectedPlaneVertexInput shape Y (packet9MarkedChiralityColour ∘ ω))).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)))) := by
  intro D Y A hz ω
  obtain ⟨_,κ₀,_,hκ₀,hHist⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  obtain ⟨κ,hκ,hMass⟩ :=
    (hPhysical i g hg j (n+1) (Nat.succ_pos n)).choose_spec.choose_spec.2.1
  let η := min κ κ₀
  have hη : 0 < η := lt_min hκ hκ₀
  have hInput (f m : ℕ) (he : Even f) (hf : 2 ≤ f) (hm : m ≤ n+1)
      (β : ReceiverLegs f) (col : Fin m → Fin 3) :
      IsFiniteMeasure (Y f m β col).variation ∧
        (∫⁻ x, referencePlanar_steinerWeight η (((2 : ℝ)^j)⁻¹ • x)
          ∂(Y f m β col).variation) < ⊤ := by
    let : Nonempty (Slots f m) := ⟨.inl ⟨0,zero_lt_two.trans_le hf⟩⟩
    exact ⟨complexMeasure_isFiniteMeasure_variation _,
      (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ η
        (min_le_left ..) _).trans_lt (hMass f m he hf hm β col)⟩
  exact (hHist i g j (n+1) η Y hη.le (min_le_right ..) hz hInput
    Fin.elim0 (packet9MarkedChiralityColour ∘ ω) (.inr pin) le_rfl shape).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
