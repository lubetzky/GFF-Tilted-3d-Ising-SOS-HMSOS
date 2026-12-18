-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Neutral Fourier tests of selected Wick occurrences -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

private theorem packet9_occurrence_vertices {f m : ℕ} {out : Fin f → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) :
    (∀ k, (selectedPlaneOccurrenceFamily d).blackVertex k = (d.pick (.inl k)).1) ∧
    (∀ k, (selectedPlaneOccurrenceFamily d).whiteVertex k = (d.pick (.inr (.inl k))).1) := by
  let A := selectedPlaneOccurrenceFamily d
  change (∀ k, A.blackVertex k = _) ∧ (∀ k, A.whiteVertex k = _)
  have hOuter (l : Fin (d.q + d.q)) :
      (finSumFinEquiv (m := d.q + d.q) (n := f)).symm (Fin.castAdd f l) = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd l
  constructor
  · intro k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]
  · intro k
    have hk : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hSplit : finSumFinEquiv.symm (k.addNat d.q) = (Sum.inr k : Fin d.q ⊕ Fin d.q) := by
      rw [hk]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]
    rw [hSplit]
    simp only [Equiv.sumAssoc_apply_inl_inr]

/-- The signed occurrence with retained field and source slots has the routed
matching readout at neutral source momenta. Both sides use its actual
ordered source allocation, Wick sign and vertex factorial. -/
theorem packet9ReferenceFieldOccurrenceFourier_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {f m : ℕ} {out : Fin f → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin f ⊕ Fin m)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation]
    (κ : Fin f ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i k := selectedPlaneDirections (d.legs i k)
    let V := selectedPlaneVertexInput d U col
    let factor := selectedPlaneOccurrenceFactor d
    (∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j U col anchor]) =
      factor * (A.wickSign * ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0 χ ψ dirs
        d.sourceSlots V κ σ) := by
  intro A χ ψ dirs V factor hInt
  obtain ⟨hb, hw⟩ := packet9_occurrence_vertices d
  exact planeHistoryRowSum_fourier_readout_of_integrable D g j hz A d.pick 0
    (fun k => (hb k).symm) (fun k => (hw k).symm) χ ψ dirs d.sourceSlots
    anchor V factor (fun H => by simpa only [one_mul] using hInt H) κ hκ

/-- The signed scalar occurrence at arbitrary source order has the routed
matching readout at neutral source momenta. Both sides use its actual
ordered source allocation, Wick sign and vertex factorial. -/
theorem packet9ReferenceOccurrenceFourier_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin 0 ⊕ Fin m)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation]
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i k := selectedPlaneDirections (d.legs i k)
    let V := selectedPlaneVertexInput d U col
    let factor := selectedPlaneOccurrenceFactor d
    (∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j U col anchor]) =
      factor * (A.wickSign * ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0 χ ψ dirs
        d.sourceSlots V κ σ) :=
  packet9ReferenceFieldOccurrenceFourier_of_historyIntegrability D g j hz d U col anchor κ hκ

/-- For a setwise successor of finite total shape variation, the
outgoing symbol sums the actual Wick matching symbols of the shapes.
The derivative factors on the retained legs use the outgoing labels. -/
theorem packet9ReferenceSuccessorSymbol_hasSum_of_occurrences
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {f m : ℕ} (out : Fin f → SelectedPlaneLeg) (V : SelectedPlaneWords)
    (col : Fin m → Fin 3) (anchor : Fin f ⊕ Fin m) (T : VectorMeasure (Pos f m) ℂ)
    (p : Fin f ⊕ Fin m → ReferenceSamplingPlane) (hp : ∑ k, p k = 0) :
    let Shape := SelectedPlaneShape (m := m) out
    let row (d : Shape) := selectedPlaneOccurrenceRow d D g j V col anchor
    (∑' d, (row d).variation Set.univ) ≠ ⊤ →
    (∀ E, MeasurableSet E → HasSum (fun d => row d E) (T E)) →
    (∀ (d : Shape) (i : Fin (d.r + 1)), IsFiniteMeasure (selectedPlaneVertexInput d V col i).variation) →
    (∀ d : Shape, ∀ H : histories d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d)
          d.pick (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d V col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    HasSum (fun d : Shape =>
      (∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (p (.inl i)) (selectedPlaneDirections (out i))) *
        (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
          ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
            (selectedPlaneVertexInput d V col) p σ)))
      (receiverLeaf D T (selectedPlaneDirections ∘ out) p) := by
  intro Shape row hMass hStep hFinite hInt
  let phase := planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) p
  have hs := routeB_hasSum_integral_of_setwise row T hMass hStep phase
    (measurable_planeRetainedTest _ _ _) (fun y => (norm_planeRetainedTest _ _ _ y).le)
  let J := ∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
    (p (.inl i)) (selectedPlaneDirections (out i))
  change HasSum _ (J * ∫ᵛ y, phase y ∂[ContinuousLinearMap.mul ℝ ℂ; T])
  refine (hs.mul_left J).congr_fun fun d => ?_
  let := hFinite d
  rw [packet9ReferenceFieldOccurrenceFourier_of_historyIntegrability
    D g j hz d V col anchor p hp (hInt d)]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
