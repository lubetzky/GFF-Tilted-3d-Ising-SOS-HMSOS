-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreFourier
public import TiltedIsing.Impl.RG.RouteBReferencePlaneProfileExchange

/-! # The tested plane label fibre as one neutral integral -/

public section

open Filter MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- At a fixed ordered source-colour word, the tested scalar plane fibre
has one neutral profile integral with the common-cut matching sum inside. -/
theorem vacuumPlaneFibre_tested_eq_integral_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {n : ℕ} (s : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w : Equiv.Perm (Fin s.q)) (U : SelectedPlaneWords) (col : Fin (n+1) → Fin 3)
    (J : Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ)) :
    let L := {legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg //
      ∀ v l, (legs v l).1.2 = (s.legs v l).1.2}
    let shape (legs : L) := vacuumShapeWithLegs s legs.val legs.property
    let V (legs : L) := selectedPlaneVertexInput (shape legs) U col
    let ν (legs : L) := selectedPlaneOccurrenceRow (shape legs) D g j U col (.inr 0)
    let G := selectedPlaneOccurrenceFamily s
    let A := relabelledFamily G b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let root := (s.sourceSlots 0).1
    let factor := selectedPlaneOccurrenceFactor s
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ l, p l) p
    let κ (p : Fin n → ReferenceSamplingPlane) := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    let F (l : Fin (n+1)) := (𝓕⁻ (J l) : 𝓢(ReferenceSamplingPlane, ℂ))
    (∀ legs v, IsFiniteMeasure ((V legs) v).variation) →
    (∀ legs, IsFiniteMeasure (ν legs).variation) →
    (∀ legs : L, ∀ H : JetKernelOneStepWickHistories G.blackVertex G.whiteVertex,
      Integrable (fun y : PlacedBlocks s.fields s.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j G s.pick (selectedPlaneBlackColour (shape legs))
          (selectedPlaneWhiteColour (shape legs)) (fun v k => selectedPlaneDirections (legs.val v k))
          H.1.val H.2.val (nativePositionHistoryPlacement G s.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (V legs)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∑ legs : L, ∫ᵛ x, (∫ z : ReferenceSamplingPlane, ∏ l, J l (z + physical D (x (.inr l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν legs]) =
      ∫ p : Fin n → ReferenceSamplingPlane, (∏ l, F l (η p l)) *
        (factor * (A.wickSign * ∑ σ : Equiv.Perm (Fin s.q),
          ∑ ω : Fin s.q → Fin 2, ∑ δ : (Σ v, Fin (s.fields v)) → JetMultiIndex,
            let a (v : Fin (s.r+1)) (k : Fin (s.fields v)) :=
              vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,k⟩)
            let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
            let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
            planeRoutedReadoutTerm D g j A pick root χ ψ (fun v k => selectedPlaneDirections (a v k))
              s.sourceSlots (fun v => U (s.fields v) (s.sources v) (a v)
                (fun l => col (s.sourceSlots.symm ⟨v,l⟩))) (κ p) σ)) := by
  classical
  intro L shape V ν G A pick root factor η κ F hFin hFinRow hInt
  letI : ∀ legs : L, IsFiniteMeasure (ν legs).variation := hFinRow
  rw [packet9RouteB_planeProfile_finiteExchange D ν (fun _ => J)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← Finset.mul_sum]
  congr 1
  have hκ : ∑ i, κ p i = 0 := by
    simp [κ, η, Fintype.sum_sum_type, Fin.sum_univ_succ]
  refine (vacuumPlaneFibre_fourier_of_integrable D g j hz s b w root U col (.inr 0)
    (κ p) hκ hFin hInt).trans ?_
  simp only [Sigma.eta, Equiv.symm_apply_apply, vacuumMatchingLegs]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
