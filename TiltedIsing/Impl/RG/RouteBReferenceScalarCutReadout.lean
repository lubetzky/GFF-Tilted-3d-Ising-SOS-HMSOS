-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarSlotTransport
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
import all TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier

/-! # Scalar Fourier readout in a common fast-slot enumeration -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The scalar Fourier readout permits arbitrary permutations of the two
fast blocks before forming the loop integrals. The signed spatial sum
absorbs their signs, with the source test and its original occurrences fixed. -/
theorem packet9RouteB_vacuumFourier_at_relabelled_cut
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin 0 ⊕ Fin m)
    (root : Fin (d.r+1))
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation]
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (b w : Equiv.Perm (Fin d.q)) :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i k := selectedPlaneDirections (d.legs i k)
    let V := selectedPlaneVertexInput d U col
    let factor := selectedPlaneOccurrenceFactor d
    let A' := relabelledFamily A b w (Equiv.refl _)
    let pick' := relabelPick d.pick b w (Equiv.refl _)
    (∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j U col anchor]) =
      factor * (A'.wickSign * ∑ σ, planeRoutedReadoutTerm D g j A' pick' root (χ ∘ b) (ψ ∘ w)
        dirs d.sourceSlots V κ σ) := by
  intro A χ ψ dirs V factor A' pick' hInt
  obtain ⟨hb,hw⟩ := packet9_occurrence_vertices d
  change (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
    ∂[ContinuousLinearMap.mul ℝ ℂ; planeHistoryRowSum D g j A d.pick 0 χ ψ dirs d.sourceSlots
      anchor V factor]) = _
  rw [planeHistoryRowSum_root_independent D g j A d.pick
    (fun k => (hb k).symm) (fun k => (hw k).symm) 0 root χ ψ dirs d.sourceSlots anchor V factor]
  have hb' (k : Fin d.q) : (pick' (.inl k)).1 = A'.blackVertex k := by
    simp only [A', pick', relabelledFamily_blackVertex, relabelPick_inl]
    exact (hb (b k)).symm
  have hw' (k : Fin d.q) : (pick' (.inr (.inl k))).1 = A'.whiteVertex k := by
    simp only [A', pick', relabelledFamily_whiteVertex, relabelPick_inr_inl]
    exact (hw (w k)).symm
  have hh := planeHistoryRowSum_fourier_readout_transfer D g j hz A d.pick root χ ψ
    dirs d.sourceSlots anchor V factor (fun H => ?_) κ hκ A' pick' hb' hw'
    (χ ∘ b) (ψ ∘ w) dirs κ hκ 1 (fun P => ?_) (fun P => ?_)
  · simpa only [mul_one] using hh
  · rw [← planeHistoryDensity_placement_root_independent D g j A d.pick
      (fun k => (hb k).symm) (fun k => (hw k).symm) H 0 root χ ψ dirs factor]
    simpa only [one_mul] using hInt H
  · simpa [A', pick'] using
      (wickSign_mul_planeConnectedWickSum_relabel D g j A d.pick χ ψ dirs P
        b w (Equiv.refl _)).symm
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
