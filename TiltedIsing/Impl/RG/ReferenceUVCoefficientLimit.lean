-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Absolute sums of anchored UV coefficient measures

The cutoff limit is formed on the whole relative-position space. In
particular a Cauchy estimate in weighted variation controls the limit
on every collision diagonal as well as off the diagonals.
-/

public section
open MeasureTheory Set
open scoped ENNReal Function

namespace TiltedIsing.Impl.RG

private theorem referenceUV_measureSeries_summable {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' n, (μ n).variation univ) ≠ ∞) (s : Set X) :
    Summable (fun n => ‖μ n s‖) := by
  have h : (∑' n, ‖μ n s‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top hμ <| ENNReal.tsum_le_tsum fun n =>
      (VectorMeasure.enorm_measure_le_variation (μ n) s).trans (measure_mono (subset_univ s))
  simpa using ENNReal.summable_toReal h

/-- An absolutely summable series of anchored coefficient measures.
The finiteness witness supplies countable additivity of the setwise
sum by absolute Fubini. -/
@[expose] noncomputable def referenceUV_sumCoefficients
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (hμ : (∑' n, (μ n).variation univ) ≠ ∞) : VectorMeasure X ℂ where
  measureOf' s := ∑' n, μ n s
  empty' := by simp
  not_measurable' s hs := by simp [VectorMeasure.not_measurable _ hs]
  m_iUnion' s hsm hsd := by
    have H : (∑' p : ℕ × ℕ, ‖μ p.1 (s p.2)‖ₑ) ≠ ∞ := by
      rw [ENNReal.tsum_prod']
      apply ne_top_of_le_ne_top hμ
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ ≤ ∑' j, (μ n).variation (s j) :=
          ENNReal.tsum_le_tsum fun j => VectorMeasure.enorm_measure_le_variation _ _
        _ = (μ n).variation (⋃ j, s j) := (measure_iUnion hsd hsm).symm
        _ ≤ _ := measure_mono (subset_univ _)
    have ha : Summable (fun p : ℕ × ℕ => μ p.1 (s p.2)) := by
      apply Summable.of_norm
      simpa using ENNReal.summable_toReal H
    have hp := ha.prod_symm.hasSum.prod_fiberwise (fun j => (ha.prod_symm.prod_factor j).hasSum)
    have he : (∑' p : ℕ × ℕ, μ p.2 (s p.1)) = ∑' n, μ n (⋃ j, s j) := by
      calc
        _ = ∑' p : ℕ × ℕ, μ p.1 (s p.2) := (Equiv.prodComm ℕ ℕ).tsum_eq _
        _ = ∑' n, ∑' j, μ n (s j) := ha.tsum_prod' (fun n => ha.prod_factor n)
        _ = _ := tsum_congr fun n => (VectorMeasure.m_iUnion _ hsm hsd).tsum_eq
    exact he ▸ hp

/-- Summing coefficient measures costs at most the sum of the individual
variation measures, even if the entire series is supported on diagonals. -/
theorem referenceUV_sumCoefficients_variation_le
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (hμ : (∑' n, (μ n).variation univ) ≠ ∞) :
    (referenceUV_sumCoefficients μ hμ).variation ≤ Measure.sum (fun n => (μ n).variation) := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  rw [Measure.sum_apply _ hs]
  have hnorm := referenceUV_measureSeries_summable μ hμ s
  change ‖∑' n, μ n s‖ₑ ≤ _
  rw [← ofReal_norm]
  calc
    _ ≤ ENNReal.ofReal (∑' n, ‖μ n s‖) := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hnorm)
    _ = ∑' n, ‖μ n s‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hnorm]
      simp only [ofReal_norm]
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => VectorMeasure.enorm_measure_le_variation _ _

/-- The positive weighted variation inequality for a cutoff series.
A weight at least one gives absolute summability and transfers the
same coefficientwise weighted majorant to the sum. -/
theorem referenceUV_weightedCoefficient_series
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (w : X → ℝ≥0∞) (hw₁ : ∀ x, 1 ≤ w x)
    (b : ℕ → ℝ≥0∞) (hb : (∑' n, b n) ≠ ∞)
    (hB : ∀ n, (∫⁻ x, w x ∂(μ n).variation) ≤ b n) :
    ∃ (hμ : (∑' n, (μ n).variation univ) ≠ ∞),
      (∫⁻ x, w x ∂(referenceUV_sumCoefficients μ hμ).variation) ≤ ∑' n, b n := by
  have hplain (n : ℕ) : (μ n).variation univ ≤ b n := by
    rw [← lintegral_one]
    exact (lintegral_mono hw₁).trans (hB n)
  have hμ := ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum hplain)
  refine ⟨hμ, (lintegral_mono' (referenceUV_sumCoefficients_variation_le μ hμ) le_rfl).trans ?_⟩
  rw [lintegral_sum_measure]
  exact ENNReal.tsum_le_tsum hB

/-- Geometrically bounded adjacent cutoff differences give an anchored
coefficient limit in exactly the same weight. No density with respect
to spatial Haar measure is required. -/
theorem referenceUV_weightedCoefficient_limit_of_cutoff_increments
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A q : ℝ≥0∞) (hA : A ≠ ∞) (hq : q < 1)
    (hstep : ∀ n, (∫⁻ x, w x ∂(μ (n+1) - μ n).variation) ≤ A*q^n) :
    ∃ μlim : VectorMeasure X ℂ, ∀ N,
      (∫⁻ x, w x ∂(μlim - μ N).variation) ≤ A*q^N*(1-q)⁻¹ := by
  let d := fun n => μ (n+1)-μ n
  let b := fun N n => A*q^(n+N)
  have hb (N : ℕ) : (∑' n, b N n) = A*q^N*(1-q)⁻¹ := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [b, pow_add]
    ac_rfl
  have hbfin (N : ℕ) : (∑' n, b N n) ≠ ∞ := by
    rw [hb]
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (ENNReal.pow_ne_top (hq.trans_le le_top).ne))
    rw [← ENNReal.tsum_geometric]
    exact (tsum_geometric_lt_top.mpr hq).ne
  obtain ⟨hd, _⟩ := referenceUV_weightedCoefficient_series d w hw (b 0) (hbfin 0)
    (fun n => by simpa [d, b] using hstep n)
  refine ⟨μ 0 + referenceUV_sumCoefficients d hd, fun N => ?_⟩
  obtain ⟨htail, htailbound⟩ := referenceUV_weightedCoefficient_series (fun n => d (n+N))
    w hw (b N) (hbfin N) (fun n => hstep (n+N))
  have he : (μ 0 + referenceUV_sumCoefficients d hd) - μ N =
      referenceUV_sumCoefficients (fun n => d (n+N)) htail := by
    apply VectorMeasure.ext
    intro s _
    change μ 0 s + (∑' n, d n s) - μ N s = ∑' n, d (n+N) s
    have hs := ((referenceUV_measureSeries_summable d hd s).of_norm).sum_add_tsum_nat_add N
    have hsum : (∑ n ∈ Finset.range N, d n s) = μ N s - μ 0 s := by
      change (∑ n ∈ Finset.range N, (μ (n+1) s - μ n s)) = _
      exact Finset.sum_range_sub (fun n => μ n s) N
    rw [hsum] at hs
    linear_combination -hs
  rw [he, ← hb]
  exact htailbound

/-- A reserve in fermion degree gives an all-degree cutoff limit.
The input has degree decay b and the requested norm pays a per
field. A single geometric sum pays for every surviving degree. -/
theorem referenceUV_allDegree_limit_of_cutoff_increments
    (X : ℕ → Type*) [∀ f, MeasurableSpace (X f)]
    (μ : ∀ f, ℕ → VectorMeasure (X f) ℂ)
    (w : ∀ f, X f → ℝ≥0∞) (hw : ∀ f x, 1 ≤ w f x)
    (A a b q : ℝ≥0∞) (hA : A ≠ ∞) (hb : b ≠ ∞)
    (hq : q < 1) (hab : a*b < 1)
    (hstep : ∀ f n, (∫⁻ x, w f x ∂(μ f (n+1) - μ f n).variation) ≤ A*b^f*q^n) :
    ∃ μlim : ∀ f, VectorMeasure (X f) ℂ, ∀ N,
      (∑' f, a^f * ∫⁻ x, w f x ∂(μlim f - μ f N).variation) ≤
        A*q^N*(1-q)⁻¹*(1-a*b)⁻¹ ∧ A*q^N*(1-q)⁻¹*(1-a*b)⁻¹ ≠ ∞ := by
  have hex f := referenceUV_weightedCoefficient_limit_of_cutoff_increments
    (μ f) (w f) (hw f) (A*b^f) q (ENNReal.mul_ne_top hA (ENNReal.pow_ne_top hb)) hq (hstep f)
  choose μlim hlim using hex
  refine ⟨μlim, ?_⟩
  intro N
  constructor
  swap
  · rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA (ENNReal.pow_ne_top (hq.trans_le le_top).ne))
      (tsum_geometric_lt_top.mpr hq).ne) (tsum_geometric_lt_top.mpr hab).ne
  calc
    _ ≤ ∑' f, a^f * (A*b^f*q^N*(1-q)⁻¹) :=
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (hlim f N)
    _ = ∑' f : ℕ, (A*q^N*(1-q)⁻¹)*(a*b)^f := by
      apply tsum_congr
      intro f
      rw [mul_pow]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end TiltedIsing.Impl.RG
