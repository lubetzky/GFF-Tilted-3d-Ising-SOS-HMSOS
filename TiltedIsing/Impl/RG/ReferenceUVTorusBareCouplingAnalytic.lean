-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPairwiseCouplingLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-! # Analytic evaluation of lifted torus coefficients

§5.7.3 [`sec:height-gaussianity`]. A bounded source test reads the entire
measure, including contact contributions. The same estimates also
apply to mixed source and surviving-field tests at fixed degree.
-/

public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG

private theorem norm_pairing_le_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (ψ : X → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ‖∫ᵛ z, ψ z ∂•μ‖ ≤ μ.variation.real univ := by
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (μ := μ) (f := ψ)
    (Filter.Eventually.of_forall hψ)
  rw [one_mul] at h
  exact h.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.opNorm_lsmul_le)

/-- The actual finite-cutoff coefficient pairings and their variation
limit are analytic in the bare coupling. The conclusion includes the
locally uniform cutoff limit required for the scalar D4 input. -/
theorem referenceUV_torusPairing_analyticCutoffLimit_of_variation
    {f q : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (M : ℕ → ℕ)
    (j : Fin f ⊕ Fin q)
    (μlim : ℕ → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    [∀ r, IsFiniteMeasure (μlim r).variation]
    (ψ : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ) (hψm : Measurable ψ)
    (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    (R : ℝ≥0) (hR : 0 < R) (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hbase : ∀ N r,
      (referenceUV_torusCoefficient (r := r) L hL v χ α (M N) h N j).variation.real univ *
        (R : ℝ)^r ≤ A)
    (hdiff : ∀ N r,
      (referenceUV_torusCoefficient (r := r) L hL v χ α (M N) h N j -
        μlim r).variation.real univ * (R : ℝ)^r ≤ A * θ^N) :
    let U := Metric.ball (0 : ℂ) R
    let c := fun N r => ∫ᵛ z, ψ z ∂•(referenceUV_torusCoefficient (r := r) L hL v χ α (M N) h N j)
    let b := fun r => ∫ᵛ z, ψ z ∂•(μlim r)
    let F := fun N (g : ℂ) => ∑' r, c N r * g^r
    let Ulim := fun g : ℂ => ∑' r, b r * g^r
    (∀ N, AnalyticOnNhd ℂ (F N) U) ∧
      AnalyticOnNhd ℂ Ulim U ∧ TendstoLocallyUniformlyOn F Ulim atTop U := by
  dsimp only
  let μ := fun N r => referenceUV_torusCoefficient (r := r) L hL v χ α (M N) h N j
  let (N r : ℕ) : IsFiniteMeasure (μ N r).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ α (M N) h N j
  have hψi (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure ν.variation] : ν.Integrable ψ :=
    (integrable_const (1 : ℝ)).mono' hψm.aestronglyMeasurable (Eventually.of_forall hψ)
  apply referenceUV_sourcePairing_analyticCutoffLimit_of_geometric _ _ R hR A θ hθ₀ hθ₁
  · intro N r
    exact (mul_le_mul_of_nonneg_right (norm_pairing_le_variation (μ N r) ψ hψ)
      (by positivity)).trans (hbase N r)
  · intro N r
    have : IsFiniteMeasure (μ N r - μlim r).variation :=
      isFiniteMeasure_of_le ((μ N r).variation + (μlim r).variation) VectorMeasure.variation_sub_le
    rw [← VectorMeasure.integral_sub_vectorMeasure (hψi (μ N r)) (hψi (μlim r))]
    exact (mul_le_mul_of_nonneg_right (norm_pairing_le_variation (μ N r - μlim r) ψ hψ)
      (by positivity)).trans (hdiff N r)

/-- The pairwise cutoff comparison from the reference bounds suffices for
analyticity of each bounded pairing. The limit is constructed for
the tested coefficients without requiring a measure-valued limit. -/
theorem referenceUV_torusPairing_analyticCutoffLimit_of_pairwiseVariation
    {f q : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (M : ℕ → ℕ)
    (j : Fin f ⊕ Fin q)
    (ψ : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ) (hψm : Measurable ψ)
    (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    (R : ℝ≥0) (hR : 0 < R) (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let μ := fun N r => referenceUV_torusCoefficient (r := r) L hL v χ α (M N) h N j
    (∀ N r, (μ N r).variation.real univ * (R : ℝ)^r ≤ A) →
    (∀ N N' r, N ≤ N' →
      (μ N' r - μ N r).variation.real univ * (R : ℝ)^r ≤ A * θ^N) →
    ∃ b : ℕ → ℂ,
      let U := Metric.ball (0 : ℂ) R
      let c := fun N r => ∫ᵛ z, ψ z ∂•(μ N r)
      let F := fun N (g : ℂ) => ∑' r, c N r * g^r
      let Ulim := fun g : ℂ => ∑' r, b r * g^r
      (∀ r, Tendsto (fun N => c N r) atTop (𝓝 (b r))) ∧
      (∀ N, AnalyticOnNhd ℂ (F N) U) ∧
        AnalyticOnNhd ℂ Ulim U ∧ TendstoLocallyUniformlyOn F Ulim atTop U := by
  intro μ hbase hdiff
  let (N r : ℕ) : IsFiniteMeasure (μ N r).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ α (M N) h N j
  have hψi (N r : ℕ) : (μ N r).Integrable ψ :=
    (integrable_const (1 : ℝ)).mono' hψm.aestronglyMeasurable (Eventually.of_forall hψ)
  apply referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise _ R hR A θ hθ₀ hθ₁
  · intro N r
    exact (mul_le_mul_of_nonneg_right (norm_pairing_le_variation (μ N r) ψ hψ)
      (by positivity)).trans (hbase N r)
  · intro N N' r hle
    have : IsFiniteMeasure (μ N' r - μ N r).variation :=
      isFiniteMeasure_of_le ((μ N' r).variation + (μ N r).variation) VectorMeasure.variation_sub_le
    rw [← VectorMeasure.integral_sub_vectorMeasure (hψi N' r) (hψi N r)]
    exact (mul_le_mul_of_nonneg_right (norm_pairing_le_variation (μ N' r - μ N r) ψ hψ)
      (by positivity)).trans (hdiff N N' r hle)

end TiltedIsing.Impl.RG
