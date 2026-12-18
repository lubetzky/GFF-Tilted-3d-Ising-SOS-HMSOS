-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosMixingCesaroVariance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Finite scalar residual sums

The interpolation residual is a finite scalar sum at every scale. This module expands its
second moment by scalar integration, then obtains convergence in probability from Markov's
inequality applied to the square. It does not form a Bochner integral with values in `L²`.
Source location: the proof of Theorem 5.58 [`thm:dimer-height-gff`]; .
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology

/-- A weighted finite scalar sum of a field indexed by the diagonal lattice. -/
noncomputable def hmsosFiniteScalarResidualSum
    {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ x ∈ S n, w n x * η x ω

/-- The rescaled scalar residual average appearing in the affine interpolation argument. -/
noncomputable def hmsosFiniteScalarResidualAverage
    {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n + 1 : ℝ) ^ 2)⁻¹ * hmsosFiniteScalarResidualSum S w η n ω

private theorem hmsosFiniteScalarResidualSum_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (hη : ∀ x, Measurable (η x)) (n : ℕ) :
    Measurable (hmsosFiniteScalarResidualSum S w η n) := by
  classical
  unfold hmsosFiniteScalarResidualSum
  exact Finset.measurable_sum _ (fun x _ =>
    (hη x).const_mul (w n x))

/-- The finite scalar sum has the covariance double sum as its second moment.  The hypotheses
only concern bounded, measurable scalar random variables; all integration is ordinary real
integration on the underlying probability space. -/
theorem hmsosFiniteScalarResidualSum_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hη : ∀ x, Measurable (η x))
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (c : (ℤ × ℤ) → ℝ)
    (hcov : ∀ x y, (∫ ω, η x ω * η y ω ∂μ) = c (y - x))
    (n : ℕ) :
    (∫ ω, (hmsosFiniteScalarResidualSum S w η n ω) ^ 2 ∂μ) =
      ∑ x ∈ S n, ∑ y ∈ S n, w n x * w n y * c (y - x) := by
  classical
  letI : IsFiniteMeasure μ := inferInstance
  have hpairInt (x y : ℤ × ℤ) :
      Integrable (fun ω => η x ω * η y ω) μ := by
    have hmeas : Measurable (fun ω => η x ω * η y ω) := (hη x).mul (hη y)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (R ^ 2) ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hx := hbound x ω
    have hy := hbound y ω
    nlinarith [mul_le_mul hx hy (abs_nonneg (η y ω)) hR]
  have hweightedPairInt (x y : ℤ × ℤ) :
      Integrable (fun ω => w n x * w n y * (η x ω * η y ω)) μ :=
    (hpairInt x y).const_mul (w n x * w n y)
  have hdoubleInt : ∀ x ∈ S n,
      Integrable (fun ω => ∑ y ∈ S n,
        w n x * w n y * (η x ω * η y ω)) μ := by
    intro x hx
    exact integrable_finsetSum _ (fun y hy => hweightedPairInt x y)
  have hpoint (ω : Ω) :
      (hmsosFiniteScalarResidualSum S w η n ω) ^ 2 =
        ∑ x ∈ S n, ∑ y ∈ S n,
          w n x * w n y * (η x ω * η y ω) := by
    unfold hmsosFiniteScalarResidualSum
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [show (fun ω => (hmsosFiniteScalarResidualSum S w η n ω) ^ 2) =
      (fun ω => ∑ x ∈ S n, ∑ y ∈ S n,
        w n x * w n y * (η x ω * η y ω)) from funext hpoint]
  rw [integral_finsetSum (S n) hdoubleInt]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_finsetSum (S n) (fun y hy => hweightedPairInt x y)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [integral_const_mul]
  rw [hcov]

/-- The average's second moment is exactly the normalized finite covariance sum. -/
theorem hmsosFiniteScalarResidualAverage_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hη : ∀ x, Measurable (η x))
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (c : (ℤ × ℤ) → ℝ)
    (hcov : ∀ x y, (∫ ω, η x ω * η y ω ∂μ) = c (y - x))
    (n : ℕ) :
    (∫ ω, (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2 ∂μ) =
      hmsosNormalizedCovarianceAverage S w c n := by
  let d : ℝ := ((n + 1 : ℝ) ^ 2)⁻¹
  have hpoint (ω : Ω) :
      (d * hmsosFiniteScalarResidualSum S w η n ω) ^ 2 =
        d ^ 2 * (hmsosFiniteScalarResidualSum S w η n ω) ^ 2 := by
    rw [mul_pow]
  rw [show (fun ω => (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2) =
      (fun ω => d ^ 2 * (hmsosFiniteScalarResidualSum S w η n ω) ^ 2) from by
        funext ω
        simpa [d, hmsosFiniteScalarResidualAverage] using hpoint ω]
  rw [integral_const_mul,
    hmsosFiniteScalarResidualSum_secondMoment μ S w η R hR hη hbound c hcov n]
  rfl

private theorem hmsosFiniteScalarResidualAverage_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ)
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (n : ℕ) :
    ∀ ω, |hmsosFiniteScalarResidualAverage S w η n ω| ≤
      ((n + 1 : ℝ) ^ 2)⁻¹ * ∑ x ∈ S n, |w n x| * R := by
  intro ω
  rw [hmsosFiniteScalarResidualAverage, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    ((n + 1 : ℝ) ^ 2)⁻¹ *
        |hmsosFiniteScalarResidualSum S w η n ω| ≤
      ((n + 1 : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ S n, |w n x * η x ω| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((n + 1 : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ S n, |w n x| * R := by
          gcongr with x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound x ω) (abs_nonneg _)

/-- A direct Chebyshev estimate for a finite scalar residual average. -/
theorem hmsosFiniteScalarResidualAverage_chebyshev
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hη : ∀ x, Measurable (η x))
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    μ.real {ω | ε ≤ |hmsosFiniteScalarResidualAverage S w η n ω|} ≤
      (∫ ω, (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2 ∂μ) / ε ^ 2 := by
  classical
  letI : IsFiniteMeasure μ := inferInstance
  let X := hmsosFiniteScalarResidualAverage S w η n
  let B := ((n + 1 : ℝ) ^ 2)⁻¹ * ∑ x ∈ S n, |w n x| * R
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hXmeas : Measurable X := by
    dsimp [X]
    exact (hmsosFiniteScalarResidualSum_measurable S w η hη n).const_mul _
  have hXbound : ∀ ω, |X ω| ≤ B := by
    intro ω
    exact hmsosFiniteScalarResidualAverage_bound S w η R hbound n ω
  have hXsq : Integrable (fun ω => X ω ^ 2) μ := by
    refine Integrable.of_bound (hXmeas.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : |X ω| ^ 2 ≤ B ^ 2 := by
      have hsumNonneg : 0 ≤ B + |X ω| := add_nonneg hB (abs_nonneg _)
      have hmul := mul_nonneg (sub_nonneg.mpr (hXbound ω)) hsumNonneg
      nlinarith
    simpa only [sq_abs] using hsq
  let f : Ω → ℝ := fun ω => ε⁻¹ ^ 2 * X ω ^ 2
  have hf : Integrable f μ := hXsq.const_mul _
  have hnonneg : 0 ≤ᵐ[μ] f := ae_of_all μ (fun ω => by dsimp [f]; positivity)
  have hset : ∀ ω ∈ {ω | ε ≤ |X ω|}, 1 ≤ f ω := by
    intro ω hω
    dsimp [f]
    have hεabs : ε ≤ |X ω| := hω
    have hεsq : ε ^ 2 ≤ |X ω| ^ 2 := by nlinarith
    rw [sq_abs] at hεsq
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hεsqne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hεne
    calc
      1 = ε ^ 2 * (ε ^ 2)⁻¹ := by field_simp [hεsqne]
      _ ≤ X ω ^ 2 * (ε ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hεsq (inv_nonneg.mpr (sq_nonneg ε))
      _ = ε⁻¹ ^ 2 * X ω ^ 2 := by rw [← inv_pow]; ring
  have hmark := hf.measure_le_integral hnonneg hset
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] at hreal
  have hint : (∫ ω, f ω ∂μ) =
      ε⁻¹ ^ 2 * ∫ ω, X ω ^ 2 ∂μ := integral_const_mul _ _
  rw [hint] at hreal
  have hfactor : ε⁻¹ ^ 2 = (ε ^ 2)⁻¹ := by ring
  rw [hfactor] at hreal
  have hfactor' : (ε ^ 2)⁻¹ * ∫ ω, X ω ^ 2 ∂μ =
      (∫ ω, X ω ^ 2 ∂μ) / ε ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  rw [hfactor'] at hreal
  change (μ {ω | ε ≤ |X ω|}).toReal ≤ _ at hreal
  simpa [X, Measure.real] using hreal

/-- If the covariance double sums vanish, the finite scalar residual average converges to zero
in probability.  This is Chebyshev applied to the directly computed scalar second moment. -/
theorem hmsosFiniteScalarResidualAverage_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hη : ∀ x, Measurable (η x))
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (c : (ℤ × ℤ) → ℝ)
    (hcov : ∀ x y, (∫ ω, η x ω * η y ω ∂μ) = c (y - x))
    (hsecond : Tendsto (hmsosNormalizedCovarianceAverage S w c) atTop (𝓝 0)) :
    TendstoInMeasure μ (hmsosFiniteScalarResidualAverage S w η) atTop (fun _ => 0) := by
  classical
  letI : IsFiniteMeasure μ := inferInstance
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hmeas (n : ℕ) : Measurable (hmsosFiniteScalarResidualAverage S w η n) := by
    exact (hmsosFiniteScalarResidualSum_measurable S w η hη n).const_mul _
  have hsecond' : Tendsto
      (fun n => ∫ ω, (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    apply hsecond.congr'
    filter_upwards [] with n
    exact (hmsosFiniteScalarResidualAverage_secondMoment μ S w η R hR hη hbound c hcov n).symm
  have hboundEvent : ∀ n,
      μ.real {ω | ε ≤ ‖hmsosFiniteScalarResidualAverage S w η n ω - 0‖} ≤
        (∫ ω, (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2 ∂μ) / ε ^ 2 := by
    intro n
    have h := hmsosFiniteScalarResidualAverage_chebyshev μ S w η R hR hη hbound
      n ε hε
    simpa [Real.norm_eq_abs] using h
  have hupper : Tendsto
      (fun n => (∫ ω, (hmsosFiniteScalarResidualAverage S w η n ω) ^ 2 ∂μ) / ε ^ 2)
      atTop (𝓝 0) := by
    have h := hsecond'.const_mul ((ε ^ 2)⁻¹)
    simpa [div_eq_mul_inv, mul_comm] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hupper (Filter.Eventually.of_forall (fun n => measureReal_nonneg))
      (Filter.Eventually.of_forall hboundEvent)

/-- Mixing decay and the support-count split feed directly into the scalar second-moment and
Chebyshev estimate. This is the finite scalar form of the interpolation residual argument
(the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosFiniteScalarResidualAverage_tendstoInMeasure_of_covarianceDecay
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Finset (ℤ × ℤ)) (w : ℕ → (ℤ × ℤ) → ℝ)
    (η : (ℤ × ℤ) → Ω → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hη : ∀ x, Measurable (η x))
    (hbound : ∀ x ω, |η x ω| ≤ R)
    (c : (ℤ × ℤ) → ℝ)
    (hcov : ∀ x y, (∫ ω, η x ω * η y ω ∂μ) = c (y - x))
    (B W C : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hcovBound : ∀ z, |c z| ≤ B)
    (hcovTendsto : Tendsto c cofinite (𝓝 0))
    (hweight : ∀ n x, x ∈ S n → |w n x| ≤ W)
    (hcard : ∀ n, ((S n).card : ℝ) ≤ C * (n + 1 : ℝ) ^ 2)
    (hnear : ∀ D : Finset (ℤ × ℤ), ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ n, (((S n).product (S n)).filter
        (fun p => p.2 - p.1 ∈ D)).card ≤ CD * (n + 1 : ℝ) ^ 2) :
    TendstoInMeasure μ (hmsosFiniteScalarResidualAverage S w η) atTop (fun _ => 0) := by
  apply hmsosFiniteScalarResidualAverage_tendstoInMeasure μ S w η R hR hη hbound c hcov
  exact hmsos_normalizedCovarianceAverage_tendsto_zero S w c B W C hB hW hC
    hcovBound hcovTendsto hweight hcard hnear

/-! ### Statement

`hmsosFiniteScalarResidualSum_secondMoment` expands the integral of the square of the finite
scalar sum into the covariance double sum. `hmsosFiniteScalarResidualAverage_chebyshev` applies
Markov's inequality to the square, and `hmsosFiniteScalarResidualAverage_tendstoInMeasure`
combines it with the covariance Cesàro limit. These declarations use scalar functions and scalar
integrals throughout; they do not identify a pointwise integral with a coeFn of an `L²`-valued
Bochner integral. `hmsosFiniteScalarResidualAverage_tendstoInMeasure_of_covarianceDecay` combines
the near/far covariance split, direct scalar second moment, and Chebyshev estimate.
-/

end TiltedIsing.Impl.Transfer

end
