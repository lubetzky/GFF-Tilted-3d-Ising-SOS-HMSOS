-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceJointHistoryGuards
import TiltedIsing.Impl.RG.RouteBReferenceProjectionMass
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # History integration at the prepared and projected words -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Finite degree activity at the common price pays each actual placed history,
both before the signed exterior projection and after it. The projection acts
on the field slots and keeps all source positions and colours. -/
theorem packet9RouteB_historyIntegrable_of_jointDegreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j M : ℕ) (κ ρ : ℝ) (B : SelectedPlaneWords),
      let D := packet7C3SelectedChart P i
      0 ≤ κ → κ ≤ κ₀ → 0 < ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) →
      let U : SelectedPlaneWords := fun f n β col =>
        ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
          (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
            (fun x => x ∘ Sum.map π.symm id)
      ∀ {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3),
        n ≤ M → ∀ (_anchor : Slots f n) (d : SelectedPlaneShape (m := n) β),
        let G := selectedPlaneOccurrenceFamily d
        let ok (V : SelectedPlaneWords) :=
          let Y := selectedPlaneVertexInput d V col
          ∀ H : histories d,
            Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
              selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j G d.pick
                (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
                (nativePositionHistoryPlacement G d.pick H 0 y.1 y.2))
              ((referenceUV_coefficientProduct Y).variation.prod (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))
        ok B ∧ ok U := by
  obtain ⟨_,κ₀,_,hκ₀,H⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j M κ ρ B D hκ hcap hρ hz hAct U f n β col hn anchor d G ok
  have hSpatial (f n : ℕ) (he : Even f) (hf : 2 ≤ f) (hn : n ≤ M) (β : ReceiverLegs f)
      (col : Fin n → Fin 3) :
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(B f n β col).variation) < ⊤ :=
    packet9RouteB_jointDegreeSum_spatial_lt_top B κ ρ hρ j M f n (zero_lt_two.trans_le hf) he hn
      (hAct n hn) β col
  have hForB := H i g j M κ B hκ hcap hz
    (fun f n he hf hn β col => ⟨complexMeasure_isFiniteMeasure_variation _,hSpatial f n he hf hn β col⟩)
    β col anchor hn d
  have hForU := H i g j M κ U hκ hcap hz (by
    intro f n he hf hn β col
    refine ⟨complexMeasure_isFiniteMeasure_variation _,?_⟩
    exact packet9RouteBReferenceProjection_mass_lt_top B β col κ (((2 : ℝ)^j)⁻¹)
      (.inl ⟨0,zero_lt_two.trans_le hf⟩) (fun γ => hSpatial f n he hf hn γ col)) β col anchor hn d
  exact ⟨hForB.1,hForU.1⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
