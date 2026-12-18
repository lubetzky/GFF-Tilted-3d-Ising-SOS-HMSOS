-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedVacuumCut
public import TiltedIsing.Impl.RG.RouteBReferencePlaneMatchingLabels
public import TiltedIsing.Impl.RG.RouteBReferenceScalarCutReadout

/-! # Fourier readout of the finite plane label fibre -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Sum the plane occurrence Fourier readouts at a common cut, keeping
all source ordinals and using one flavour per matched line. -/
theorem vacuumPlaneFibre_fourier_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w : Equiv.Perm (Fin s.q)) (root : Fin (s.r+1))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin 0 ⊕ Fin m)
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    let L := {legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg //
      ∀ v l, (legs v l).1.2 = (s.legs v l).1.2}
    let shape (legs : L) := vacuumShapeWithLegs s legs.val legs.property
    let V (legs : L) := selectedPlaneVertexInput (shape legs) U col
    let G := selectedPlaneOccurrenceFamily s
    let A := relabelledFamily G b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let factor := selectedPlaneOccurrenceFactor s
    (∀ legs v, IsFiniteMeasure ((V legs) v).variation) →
    (∀ legs : L, ∀ H : JetKernelOneStepWickHistories G.blackVertex G.whiteVertex,
      Integrable (fun y : PlacedBlocks s.fields s.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j G s.pick (selectedPlaneBlackColour (shape legs))
          (selectedPlaneWhiteColour (shape legs)) (fun v k => selectedPlaneDirections (legs.val v k))
          H.1.val H.2.val (nativePositionHistoryPlacement G s.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (V legs)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∑ legs : L, ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow (shape legs) D g j U col anchor]) =
      factor * (A.wickSign * ∑ σ : Equiv.Perm (Fin s.q),
        ∑ ω : Fin s.q → Fin 2, ∑ δ : (Σ v, Fin (s.fields v)) → JetMultiIndex,
          let a (v : Fin (s.r+1)) (k : Fin (s.fields v)) :=
            vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,k⟩)
          planeRoutedReadoutTerm D g j A pick root
            (fun i => (a (pick (.inl i)).1 (pick (.inl i)).2).1.1)
            (fun i => (a (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1.1)
            (fun v k => selectedPlaneDirections (a v k)) s.sourceSlots
            (fun v => U (s.fields v) (s.sources v) (a v)
              (fun l => col (s.sourceSlots.symm ⟨v,l⟩))) κ σ) := by
  classical
  intro L shape V G A pick factor hFin hInt
  let term (legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg) (σ : Equiv.Perm (Fin s.q)) :=
    planeRoutedReadoutTerm D g j A pick root
      (fun i => (legs (pick (.inl i)).1 (pick (.inl i)).2).1.1)
      (fun i => (legs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1.1)
      (fun v k => selectedPlaneDirections (legs v k)) s.sourceSlots
      (fun v => U (s.fields v) (s.sources v) (legs v) (fun l => col (s.sourceSlots.symm ⟨v,l⟩))) κ σ
  have hRow (legs : L) :
      (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow (shape legs) D g j U col anchor]) =
      factor * (A.wickSign * ∑ σ, term legs.val σ) := by
    letI : ∀ v, IsFiniteMeasure ((V legs) v).variation := hFin legs
    exact packet9RouteB_vacuumFourier_at_relabelled_cut D g j hz (shape legs) U col
      anchor root κ hκ b w (hInt legs)
  simp_rw [hRow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  exact planeVacuumMatching_sumLabels D g j s b w σ root U col κ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
