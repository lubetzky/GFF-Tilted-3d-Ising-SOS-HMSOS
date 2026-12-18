-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneTestedFibreFourier
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
import all TiltedIsing.Impl.RG.RouteBReferenceShapeFibre

/-! # The plane allocation on the common fast cut -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- Regroup the actual tested plane fibre by the ordered source
colours and expose the relabelled matching sum in each neutral Fourier
integral. The scalar sign and the physical normalization are retained. -/
theorem packet9RouteB_planeAllocation_eq_rootedFourier_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {r n : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin (n+1) → Fin (r+1))
    (U : SelectedPlaneWords) (a : Fin (n+1) → EdgeSourceProfiles) (k : ℕ+) :
    let L := {legs : ∀ i, Fin (d.degree i+2) → SelectedPlaneLeg // ∀ i l, (legs i l).1.2 = d.color i l}
    let zero : L := ⟨fun i l => ((false, d.color i l), JetMultiIndex.zero), fun _ _ => rfl⟩
    let s := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) zero.val owner
      (by exact packet9RouteBVacuumLegs_balanced d zero.val zero.property)
    let shape (l : L) := vacuumShapeWithLegs s l.val l.property
    let S (l : L) := (packet9RouteBVacuumShapeFibreEquiv d owner l).val
    let J (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = col l then 1 else 0) (a l) k true
    let N := (-1 : ℂ)^(n+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    let G := selectedPlaneOccurrenceFamily s
    let factor := selectedPlaneOccurrenceFactor s
    (∀ col l v, IsFiniteMeasure (selectedPlaneVertexInput (shape l) U col v).variation) →
    (∀ col l, IsFiniteMeasure (selectedPlaneOccurrenceRow (S l) D g j U col (.inr 0)).variation) →
    (∀ col l, ∀ H : JetKernelOneStepWickHistories G.blackVertex G.whiteVertex,
      Integrable (fun y : PlacedBlocks s.fields s.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j G s.pick (selectedPlaneBlackColour (shape l))
          (selectedPlaneWhiteColour (shape l)) (fun v k => selectedPlaneDirections (l.val v k))
          H.1.val H.2.val (nativePositionHistoryPlacement G s.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput (shape l) U col)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    ∀ b w : Equiv.Perm (Fin s.q),
    let A := relabelledFamily G b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ l, p l) p
    let F (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) := (𝓕⁻ (J col l) : 𝓢(ReferenceSamplingPlane, ℂ))
    (∑' x : (Fin (n+1) → Fin 3) × L, N *
      ∫ᵛ y, (∫ z : ReferenceSamplingPlane, ∏ l, J x.1 l (z + physical D (y (.inr l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow (S x.2) D g j U x.1 (.inr 0)]) =
      N * ∑ col : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane, (∏ l, F col l (η p l)) *
        (factor * (A.wickSign * ∑ σ : Equiv.Perm (Fin s.q),
          ∑ ω : Fin s.q → Fin 2, ∑ δ : (Σ v, Fin (s.fields v)) → JetMultiIndex,
            let legs (v : Fin (s.r+1)) (l : Fin (s.fields v)) :=
              vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,l⟩)
            let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
            let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
            planeRoutedReadoutTerm D g j A pick (s.sourceSlots 0).1 χ ψ
              (fun v l => selectedPlaneDirections (legs v l)) s.sourceSlots
              (fun v => U (s.fields v) (s.sources v) (legs v) (fun l => col (s.sourceSlots.symm ⟨v,l⟩)))
              (Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)) σ)) := by
  classical
  intro L zero s shape S J N G factor hFin hFinRow hInt b w A pick η F
  have hShape (l : L) : S l = shape l := vacuumShapeFibre_fixedCut d owner l
  simp_rw [hShape]
  rw [tsum_mul_left, tsum_fintype, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro col _
  have hf (l : L) : IsFiniteMeasure (selectedPlaneOccurrenceRow (shape l) D g j U col (.inr 0)).variation := by
    rw [← hShape]
    exact hFinRow col l
  exact vacuumPlaneFibre_tested_eq_integral_of_integrable D g j hz s b w U col (J col)
    (hFin col) hf (hInt col)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
