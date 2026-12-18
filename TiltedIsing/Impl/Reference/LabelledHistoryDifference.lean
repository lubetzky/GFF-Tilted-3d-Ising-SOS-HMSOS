-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedLimit
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
import Mathlib.Tactic

/-! # Signed input differences before taking a history norm -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At a fixed signed history, the two coefficient products telescope
before the placement measure is integrated and before their variations
are taken. Every summand uses the same labelled density and output
coordinates, with a signed difference at one input block. -/
theorem pinnedHistoryPushforward_product_sub_eq_sum
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (m : Measure Y) [SigmaFinite m]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D) (M : Y → ℝ)
    (hM : Integrable M m) (hBound : ∀ p, ‖D p‖ ≤ M p.2)
    (keep : (∀ i, X i) × Y → Z) (hk : Measurable keep) :
    let W (i j : Fin n) := if j = i then μ j - ν j else if j < i then μ j else ν j
    let P (U : ∀ i, VectorMeasure (X i) ℂ) :=
      pinnedHistoryPushforward (referenceUV_coefficientProduct U) m D keep
    P μ - P ν = ∑ i, P (W i) := by
  classical
  intro W P
  have hW (i j : Fin n) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  have hμ : IsFiniteMeasure (referenceUV_coefficientProduct μ).variation :=
    referenceUV_coefficientProduct_finite _
  have hν : IsFiniteMeasure (referenceUV_coefficientProduct ν).variation :=
    referenceUV_coefficientProduct_finite _
  have hWprod (i : Fin n) : IsFiniteMeasure (referenceUV_coefficientProduct (W i)).variation :=
    referenceUV_coefficientProduct_finite _
  ext s hs : 1
  let B := ContinuousLinearMap.mul ℝ ℂ
  let J (x : ∀ i, X i) := ∫ y, s.indicator (fun _ : Z => (1 : ℂ)) (keep (x,y)) * D (x,y) ∂m
  let ev : VectorMeasure Z ℂ →+ ℂ :=
    { toFun := fun ρ => ρ s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hJ : Measurable J :=
    (((measurable_const.indicator hs).comp hk).mul hD).stronglyMeasurable.integral_prod_right.measurable
  have hJb (x : ∀ i, X i) : ‖J x‖ ≤ ∫ y, ‖M y‖ ∂m := by
    apply norm_integral_le_of_norm_le hM.norm
    apply ae_of_all
    intro y
    by_cases hy : keep (x,y) ∈ s
    · simpa only [indicator_of_mem hy, Pi.one_apply, one_mul, Real.norm_eq_abs] using
        (hBound (x,y)).trans (le_abs_self (M y))
    · simp [hy]
  have hJint (ω : VectorMeasure (∀ i, X i) ℂ) [IsFiniteMeasure ω.variation] :
      ω.Integrable J :=
    Integrable.of_bound hJ.aestronglyMeasurable _ (ae_of_all _ hJb)
  have hP (U : ∀ i, VectorMeasure (X i) ℂ)
      [IsFiniteMeasure (referenceUV_coefficientProduct U).variation] :
      (P U) s = ∫ᵛ x, J x ∂[B; referenceUV_coefficientProduct U] :=
    pinnedHistoryPushforward_apply_of_sectionEnvelope (referenceUV_coefficientProduct U) m D hD M hM hBound keep hk s hs
  change ev (P μ - P ν) = ev (∑ i : Fin n, P (W i))
  rw [map_sub, map_sum]
  change (P μ) s - (P ν) s = ∑ i : Fin n, (P (W i)) s
  simp_rw [hP]
  rw [← VectorMeasure.integral_sub_vectorMeasure (hJint _) (hJint _),
    referenceUV_coefficientProduct_sub_eq_sum μ ν]
  exact VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hJint _)

end TiltedIsing.Impl.Reference.Packet7R1
