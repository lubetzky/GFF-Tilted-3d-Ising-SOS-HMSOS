-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledHistoryMass
import Mathlib.Tactic

/-! # Weighted variation of one signed placement difference -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At a fixed placement, a signed coefficient difference is charged
to one incoming vertex at a time. The other vertices can carry their
original spatial weights, and the placement has the same envelope as
in the estimate with a single tuple of inputs. -/
theorem pinnedHistoryPushforward_weightedDifference_le_of_section
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (m : Measure Y) [SigmaFinite m]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D) (M : Y → ℝ)
    (hM : Integrable M m) (hBound : ∀ p, ‖D p‖ ≤ M p.2)
    (keep : (∀ i, X i) × Y → Z) (hkeep : Measurable keep)
    (Win : ∀ i, X i → ENNReal) (hin : ∀ i, Measurable (Win i))
    (Wout : Z → ENNReal) (hout : Measurable Wout) (B : ENNReal)
    (hsection : ∀ x, (∫⁻ y, ‖D (x,y)‖ₑ * Wout (keep (x,y)) ∂m) ≤
      (∏ i, Win i (x i)) * B) :
    let W (i j : Fin n) := if j = i then μ j - ν j else if j < i then μ j else ν j
    let P (U : ∀ i, VectorMeasure (X i) ℂ) :=
      pinnedHistoryPushforward (referenceUV_coefficientProduct U) m D keep
    (∫⁻ z, Wout z ∂(P μ - P ν).variation) ≤
      (∑ i, ∏ j, ∫⁻ x, Win j x ∂(W i j).variation) * B := by
  classical
  intro W P
  have hW (i j : Fin n) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  have hDint (i : Fin n) :
      Integrable D ((referenceUV_coefficientProduct (W i)).variation.prod m) := by
    let τ := referenceUV_coefficientProduct (W i)
    have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
    have h := hM.comp_snd (μ := τ.variation)
    exact h.mono hD.aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (hBound p).trans (le_abs_self (M p.2)))
  rw [pinnedHistoryPushforward_product_sub_eq_sum μ ν m D hD M hM hBound keep hkeep]
  change (∫⁻ z, Wout z ∂(∑ i, P (W i)).variation) ≤ _
  calc
    _ ≤ ∑ i, ∫⁻ z, Wout z ∂(P (W i)).variation :=
      (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ _) le_rfl).trans_eq
        (lintegral_finsetSum_measure _ _ _)
    _ ≤ ∑ i, (∏ j, ∫⁻ x, Win j x ∂(W i j).variation) * B := by
      exact Finset.sum_le_sum fun i _ =>
        pinnedHistoryPushforward_weightedMass_le_of_section (W i) m D hD (hDint i)
          keep hkeep Win hin Wout hout B hsection
    _ = _ := (Finset.sum_mul ..).symm

end TiltedIsing.Impl.Reference.Packet7R1
