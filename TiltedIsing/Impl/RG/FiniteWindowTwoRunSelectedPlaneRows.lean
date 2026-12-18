-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunFiniteReference
public import TiltedIsing.Impl.Reference.PlaneWickReadout
import Mathlib.Tactic

/-! # Labelled plane occurrence rows for the selected two-source run

This file records the concrete occurrence shape used by the plane Wick readout. It retains the
ordered source slots within each endpoint, the two edge colours, both cut legs, and all external
legs. The readout theorem is for one occurrence shape; summing the selected shapes and proving
the seed and restart identities remain separate obligations (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run
).
-/

@[expose] public section

open MeasureTheory Classical
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

/-- A field leg carries its chirality, edge colour, and the ordered derivatives assigned to it. -/
abbrev SelectedPlaneLeg := (Bool × Bool) × JetMultiIndex

/-- Input coefficients for the plane occurrence expansion, indexed by field and source slots. -/
abbrev SelectedPlaneWords := ∀ f m : ℕ, (Fin f → SelectedPlaneLeg) →
  (Fin m → Fin 3) →
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ

/-- One actual Wick occurrence shape. The source equivalence fixes ordered within-endpoint source
ordinals; the chosen fast legs retain both colours and the external cut legs. -/
structure SelectedPlaneShape {n m : ℕ} (out : Fin n → SelectedPlaneLeg) where
  r : ℕ
  fields : Fin (r + 1) → ℕ
  fields_even : ∀ i, Even (fields i)
  fields_positive : ∀ i, 0 < fields i
  sources : Fin (r + 1) → ℕ
  legs : ∀ i, Fin (fields i) → SelectedPlaneLeg
  q : ℕ
  pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (fields i)
  sourceSlots : Fin m ≃ Σ i, Fin (sources i)
  sourceSlots_ordered : ∀ i, StrictMono (fun k => sourceSlots.symm ⟨i, k⟩)
  black : ∀ k, let p := pick (.inl k); (legs p.1 p.2).1.2 = true
  white : ∀ k, let p := pick (.inr (.inl k)); (legs p.1 p.2).1.2 = false
  black_ordered : StrictMono (fun k => jetKernelOneStepInputEnum fields (pick (.inl k)))
  white_ordered : StrictMono (fun k => jetKernelOneStepInputEnum fields (pick (.inr (.inl k))))
  output : ∀ k, let p := pick (.inr (.inr k)); legs p.1 p.2 = out k

variable {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
variable (d : SelectedPlaneShape (m := m) out)

/-- The Gaussian occurrence family of the labelled shape, with black and white cut legs placed
before the retained external legs. -/
def selectedPlaneOccurrenceFamily : GaussianOccurrenceFamily (Fin (d.r + 1))
    (d.q + d.q + n) :=
  let split : Fin (d.q + d.q + n) ≃ (Fin d.q ⊕ Fin d.q) ⊕ Fin n :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d.fields)
    (((split.trans (Equiv.sumAssoc _ _ _)).trans d.pick).trans
      (jetKernelOneStepInputEnum d.fields))

/-- The colour carried by the black fast slot at one selected mode. -/
def selectedPlaneBlackColour (k : Fin d.q) : Bool :=
  let p := d.pick (.inl k)
  (d.legs p.1 p.2).1.1

/-- The colour carried by the white fast slot at one selected mode. -/
def selectedPlaneWhiteColour (k : Fin d.q) : Bool :=
  let p := d.pick (.inr (.inl k))
  (d.legs p.1 p.2).1.1

/-- Derivative directions at a field leg, in the source's ordered coordinate convention. -/
def selectedPlaneDirections (a : SelectedPlaneLeg) : List (Fin 2) :=
  List.replicate (a.2.val 0) 0 ++ List.replicate (a.2.val 1) 1

/-- The plane coefficient word at one vertex, with source colours read through the retained source
ordinal rather than through the endpoint alone. -/
def selectedPlaneVertexInput (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (i : Fin (d.r + 1)) :
    VectorMeasure ((Fin (d.fields i) ⊕ Fin (d.sources i)) → ℝ × ℝ) ℂ :=
  U (d.fields i) (d.sources i) (d.legs i)
    (fun k => col (d.sourceSlots.symm ⟨i, k⟩))

/-- The factorial normalization for the ordered vertex and external-leg lists. -/
def selectedPlaneOccurrenceFactor (d : SelectedPlaneShape (m := m) out) : ℂ :=
  (((d.r + 1).factorial : ℂ) * n.factorial)⁻¹

/-- The actual plane row attached to this occurrence shape, before summing over shapes. -/
def selectedPlaneOccurrenceRow (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin n ⊕ Fin m) :
    VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ :=
  planeHistoryRowSum D g j (selectedPlaneOccurrenceFamily d) d.pick 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor
    (fun i => selectedPlaneVertexInput d U col i) (selectedPlaneOccurrenceFactor d)

/-- Reading a labelled plane occurrence row against a bounded measurable test gives the placed
connected Wick expansion with the same retained source ordinals and cut-leg order. -/
theorem selectedPlaneOccurrenceRow_readout
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (anchor : Fin n ⊕ Fin m)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation]
    (hint : ∀ H : JetKernelOneStepWickHistories
        (selectedPlaneOccurrenceFamily d).blackVertex
        (selectedPlaneOccurrenceFamily d).whiteVertex,
      Integrable
        (fun p : PlacedBlocks d.fields d.sources ×
            (Fin H.1.val.toList.length → ℝ × ℝ) =>
          selectedPlaneOccurrenceFactor d *
            planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d) d.pick
              (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
              (fun i k => selectedPlaneDirections (d.legs i k))
              H.1.val H.2.val
              (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
                p.1 p.2))
        ((referenceUV_coefficientProduct (fun i => selectedPlaneVertexInput d U col i)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length =>
            (volume : Measure (ℝ × ℝ)))))
    (test : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (htest : Measurable test)
    (K : ℝ) (hK : ∀ z, ‖test z‖ ≤ K) :
    (∫ᵛ z, test z ∂[ContinuousLinearMap.mul ℝ ℂ;
      selectedPlaneOccurrenceRow d D g j U col anchor]) =
      ∫ᵛ y, (∫ Z, test (referenceUV_reanchor anchor
          (placedRetained d.pick d.sourceSlots
            (nativePositionVertexPlacement 0 y Z))) *
        (selectedPlaneOccurrenceFactor d *
          ((selectedPlaneOccurrenceFamily d).wickSign *
            planeConnectedWickSum D g j (selectedPlaneOccurrenceFamily d) d.pick
              (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
              (fun i k => selectedPlaneDirections (d.legs i k))
              (nativePositionVertexPlacement 0 y Z)))
          ∂Measure.pi (fun _ : {i : Fin (d.r + 1) // i ≠ 0} =>
            (volume : Measure (ℝ × ℝ))))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_coefficientProduct
            (fun i => selectedPlaneVertexInput d U col i)] := by
  have hint' : ∀ H : JetKernelOneStepWickHistories
      (selectedPlaneOccurrenceFamily d).blackVertex
      (selectedPlaneOccurrenceFamily d).whiteVertex,
    Integrable
      (fun p : PlacedBlocks d.fields d.sources ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (selectedPlaneOccurrenceFactor d *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d) d.pick
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i k => selectedPlaneDirections (d.legs i k))
            H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0
              p.1 p.2)))
      ((referenceUV_coefficientProduct (fun i => selectedPlaneVertexInput d U col i)).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length =>
          (volume : Measure (ℝ × ℝ)))) := by
    intro H
    simpa only [one_mul] using hint H
  simpa only [selectedPlaneOccurrenceRow, selectedPlaneVertexInput,
    selectedPlaneOccurrenceFactor, selectedPlaneOccurrenceFamily,
    selectedPlaneBlackColour, selectedPlaneWhiteColour, selectedPlaneDirections,
    one_mul] using
    planeHistoryRowSum_readout_of_integrable D g j hz
      (selectedPlaneOccurrenceFamily d) d.pick 0 (selectedPlaneBlackColour d)
      (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots anchor
      (fun i => selectedPlaneVertexInput d U col i) (selectedPlaneOccurrenceFactor d)
      hint' test htest K hK

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
