-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledHistoryDifference
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.Tactic

/-! # Weighted mass of a pinned placement and its signed difference -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The selected tree and the residual minor partition the derivative
order of the two contracted colours. -/
theorem labelledHistory_contracted_order
    {q n : ℕ} (H : ContractionHistory q n) (d e : Fin q → List (Fin 2)) :
    (∑ i, (d i).length) + (∑ i, (e i).length) =
      (∑ i : Fin n, ((d (jetKernelOneStepHistoryBlackEmbedding H i)).length +
        (e (jetKernelOneStepHistoryWhiteEmbedding H i)).length)) +
      ((∑ i, (d (contractionResidualBlack H i)).length) +
        (∑ i, (e (contractionResidualWhite H i)).length)) := by
  classical
  have hn := contractionHistory_le H
  have hd := ((wickBlackSlots H hn).sum_comp (fun i => (d i).length)).symm
  have he := ((wickWhiteSlots H hn).sum_comp (fun i => (e i).length)).symm
  simp [Fintype.sum_sum_type, wickBlackSlots, wickWhiteSlots, selectedResidualEquiv] at hd he
  rw [hd, he, Finset.sum_add_distrib]
  ac_rfl

/-- A pinned pushforward with a product section envelope has a weighted
coefficient bound. The section weights and the output weight can use the
same incoming spatial radius. The estimate also applies to any of the
mixed products in the signed tuple difference. -/
theorem pinnedHistoryPushforward_weightedMass_le_of_section
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (m : Measure Y) [SigmaFinite m]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D)
    (hDi : Integrable D ((referenceUV_coefficientProduct μ).variation.prod m))
    (keep : (∀ i, X i) × Y → Z) (hkeep : Measurable keep)
    (Win : ∀ i, X i → ENNReal) (hin : ∀ i, Measurable (Win i))
    (Wout : Z → ENNReal) (hout : Measurable Wout) (B : ENNReal)
    (hsection : ∀ x, (∫⁻ y, ‖D (x,y)‖ₑ * Wout (keep (x,y)) ∂m) ≤
      (∏ i, Win i (x i)) * B) :
    (∫⁻ z, Wout z ∂(pinnedHistoryPushforward (referenceUV_coefficientProduct μ) m D keep).variation)
      ≤ (∏ i, ∫⁻ x, Win i x ∂(μ i).variation) * B := by
  classical
  let τ := referenceUV_coefficientProduct μ
  have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite μ
  have hprod : Measurable (fun x : ∀ i, X i => ∏ i, Win i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hin i).comp (measurable_pi_apply i)
  calc
    _ ≤ ∫⁻ p, ‖D p‖ₑ * Wout (keep p) ∂(τ.variation.prod m) :=
      (pinnedHistoryPushforward_spec τ m D hD hDi keep hkeep).2.1 Wout hout
    _ ≤ ∫⁻ x, (∏ i, Win i (x i)) * B ∂τ.variation := by
      rw [lintegral_prod (fun p : (∀ i, X i) × Y => ‖D p‖ₑ * Wout (keep p))
        (hD.enorm.mul (hout.comp hkeep)).aemeasurable]
      exact lintegral_mono hsection
    _ ≤ ∫⁻ x, (∏ i, Win i (x i)) * B ∂Measure.pi (fun i => (μ i).variation) :=
      lintegral_mono' (referenceUV_coefficientProduct_variation_le μ) le_rfl
    _ = _ := by rw [lintegral_mul_const _ hprod, lintegral_pi_mul _ _ hin]

end TiltedIsing.Impl.Reference.Packet7R1
