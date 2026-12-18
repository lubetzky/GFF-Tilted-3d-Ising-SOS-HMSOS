-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePlacedPushforwardDilation
import all TiltedIsing.Impl.Reference.PlanePlacedPushforwardDilation
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
import TiltedIsing.Impl.Reference.PlaneCoefficientProductDilation

/-! # Complex field conversion on signed placed histories -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed placed history is complex-linear in the incoming coefficient
measure. The norm of the scalar only enters the integrability check. -/
theorem pinnedHistoryPushforward_complex_smul
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hD : Measurable D) (hInt : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hKeep : Measurable keep) (c : ℂ) :
    pinnedHistoryPushforward (c • μ) m D keep = c • pinnedHistoryPushforward μ m D keep := by
  have hc : Integrable D ((c • μ).variation.prod m) := by
    rw [VectorMeasure.variation_smul, Measure.prod_smul_left]
    exact hInt.smul_measure_nnreal
  ext s hs
  rw [VectorMeasure.smul_apply,
    pinnedHistoryPushforward_apply_indicator (c • μ) m D hD hc keep hKeep hs,
    pinnedHistoryPushforward_apply_indicator μ m D hD hInt keep hKeep hs]
  let test := s.indicator (fun _ : Z => (1 : ℂ))
  have hTest : Measurable (fun p => test (keep p) * D p) :=
    ((measurable_const.indicator hs).comp hKeep).mul hD
  have hNorm (p : X × Y) : ‖test (keep p)‖ ≤ 1 := by
    by_cases h : keep p ∈ s <;> simp [test, h]
  have hTestInt : Integrable (fun p => test (keep p) * D p) (μ.variation.prod m) :=
    hInt.bdd_mul (((measurable_const.indicator hs).comp hKeep).aestronglyMeasurable)
      (ae_of_all _ hNorm)
  exact vectorIntegral_smul_complexMeasure μ c (fun x => ∫ y, test (keep (x,y)) * D (x,y) ∂m)
    hTest.stronglyMeasurable.integral_prod_right'.measurable hTestInt.integral_prod_left

/-- Converting each incoming block multiplies the placed row by the
product of the complex field factors. -/
theorem pinnedHistoryPushforward_complex_smul_blocks
    {n : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (m : Measure Y) [SigmaFinite m]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D)
    (hInt : Integrable D ((referenceUV_coefficientProduct U).variation.prod m))
    (keep : (∀ i, X i) × Y → Z) (hKeep : Measurable keep) (c : Fin n → ℂ) :
    pinnedHistoryPushforward (referenceUV_coefficientProduct (fun i => c i • U i)) m D keep =
      (∏ i, c i) • pinnedHistoryPushforward (referenceUV_coefficientProduct U) m D keep := by
  have h := referenceUV_coefficientProduct_scaled_maps U (fun _ => id) (fun _ => measurable_id) c
  have hMap : (fun (x : ∀ i, X i) i => id (x i)) = id := rfl
  rw [hMap] at h
  simp only [VectorMeasure.map_id, id_eq] at h
  rw [h]
  let : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  exact pinnedHistoryPushforward_complex_smul _ m D hD hInt keep hKeep _

end TiltedIsing.Impl.Reference.Packet7R1
