-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrating the closed image sums with the absolute budget retained -/

public section
open MeasureTheory
open scoped Classical

namespace TiltedIsing.Impl.RG

/-- The common signed image coefficients can be integrated over the
forest parameters. A single summable, parameter-independent envelope
controls the absolute image mass and permits the two closing predicates
to be imposed before or after the forest integral. -/
theorem torusFirstStep_closingImage_hasSum_integral
    {I X : Type*} [Countable I] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (closed : I → Prop) (image : I → X → ℂ) (row : X → ℂ)
    (bound weight : I → ℝ) (hw : ∀ i, 1 ≤ weight i)
    (hm : ∀ i, AEStronglyMeasurable (image i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, weight i * ‖image i x‖ ≤ bound i)
    (hs : Summable bound)
    (hrow : ∀ᵐ x ∂μ, HasSum (fun i => if closed i then image i x else 0) (row x)) :
    HasSum (fun i => if closed i then ∫ x, image i x ∂μ else 0) (∫ x, row x ∂μ) ∧
    Summable (fun i => weight i * ‖∫ x, image i x ∂μ‖) ∧
    (∑' i, weight i * ‖∫ x, image i x ∂μ‖) ≤ ∑' i, bound i := by
  have hnorm (i : I) : ∀ᵐ x ∂μ, ‖image i x‖ ≤ bound i :=
    (hb i).mono fun x hx => (le_mul_of_one_le_left (norm_nonneg _) (hw i)).trans hx
  have hnonneg i : 0 ≤ bound i := by
    obtain ⟨x, hx⟩ := (hnorm i).exists
    exact (norm_nonneg _).trans hx
  have hmeasure (i : I) :
      AEStronglyMeasurable (fun x => if closed i then image i x else 0) μ := by
    by_cases h : closed i
    · simpa only [h, ite_true] using hm i
    · simpa only [h, ite_false] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : ℂ)) μ)
  have hle (i : I) : ∀ᵐ x ∂μ, ‖if closed i then image i x else 0‖ ≤ bound i :=
    (hnorm i).mono fun x hx => by split; exacts [hx, by simpa only [norm_zero] using hnonneg i]
  have H := hasSum_integral_of_dominated_convergence (μ := μ) (fun i _ => bound i)
    hmeasure hle (Filter.Eventually.of_forall fun _ => hs) (integrable_const _) hrow
  have hsum : HasSum (fun i => if closed i then ∫ x, image i x ∂μ else 0) (∫ x, row x ∂μ) := by
    convert H using 1
    funext i
    by_cases h : closed i <;> simp [h]
  have hmass (i : I) : weight i * ‖∫ x, image i x ∂μ‖ ≤ bound i := by
    have hc (x : X) : ‖(weight i : ℂ) * image i x‖ = weight i * ‖image i x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hw i))]
    have hh := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => (weight i : ℂ) * image i x)
      ((hb i).mono fun x hx => (hc x).trans_le hx)
    rw [integral_const_mul, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hw i))] at hh
    exact hh
  have h := hs.of_nonneg_of_le (fun i => mul_nonneg (zero_le_one.trans (hw i)) (norm_nonneg _)) hmass
  exact ⟨hsum, h, h.tsum_le_tsum hmass hs⟩

end TiltedIsing.Impl.RG
