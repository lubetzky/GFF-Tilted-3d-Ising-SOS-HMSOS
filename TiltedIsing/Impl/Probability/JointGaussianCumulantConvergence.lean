-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.GaussianCumulantConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.CramerWold
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Joint Gaussian convergence from projected cumulants

See the proof of Theorem 5.58 [`thm:dimer-height-gff`]. The covariance matrix is fixed
before the projection quantifier. A positive semidefinite matrix allows degenerate
projections and a singular joint limit. -/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory Topology RealInnerProductSpace

namespace TiltedIsing.Impl.Probability

private theorem gaussian_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).map (fun x => ⟪x, t⟫) =
      gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ t
  have hL : (fun x : EuclideanSpace ℝ ι => ⟪x, t⟫) = L := by
    funext x
    exact real_inner_comm t x
  have hvar : Var[L; multivariateGaussian 0 S] = t ⬝ᵥ S *ᵥ t := by
    change Var[fun x => ⟪t, x⟫; multivariateGaussian 0 S] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id t, covarianceBilin_multivariateGaussian hS]
  rw [hL, IsGaussian.map_eq_gaussianReal L, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero, hvar]

/-- Cramér–Wold for a sequence with varying sample spaces. The characteristic function calculation
is the one in Mathlib's `TendstoInDistribution.of_inner`. -/
private theorem tendstoInDistribution_of_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → E}
    {Q : Measure E} [IsProbabilityMeasure Q] (hX : ∀ n, AEMeasurable (X n) (P n))
    (h : ∀ t : E, TendstoInDistribution (fun n x => ⟪X n x, t⟫) atTop
      (fun x => ⟪x, t⟫) P Q) :
    TendstoInDistribution X atTop id P Q := by
  refine TendstoInDistribution.of_tendsto_charFun hX measurable_id.aemeasurable fun t => ?_
  rw [charFun_map_eq_charFun_map_inner_one measurable_id.aemeasurable]
  exact ((h t).tendsto_charFun 1).congr fun n =>
    (charFun_map_eq_charFun_map_inner_one (hX n) t).symm

/-- If every real projection has all moments, asymptotic mean zero, limiting variance given
by the same covariance matrix, and vanishing higher cumulants, the finite vector converges
in law to the centred Gaussian with that covariance. -/
theorem tendstoInDistribution_multivariateGaussian_of_cumulants
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hX : ∀ n, AEMeasurable (X n) (P n))
    (hLp : ∀ t n (k : ℕ), MemLp (fun x => ⟪X n x, t⟫) k (P n))
    (hmean : ∀ t, Tendsto (fun n => ∫ x, ⟪X n x, t⟫ ∂P n) atTop (𝓝 0))
    (hvar : ∀ t, Tendsto (fun n => Var[fun x => ⟪X n x, t⟫; P n]) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (hc : ∀ t k, 3 ≤ k →
      Tendsto (fun n => realCumulant (P n) (fun x => ⟪X n x, t⟫) k) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id P (multivariateGaussian 0 S) := by
  refine tendstoInDistribution_of_inner hX fun t => ?_
  have ht : 0 ≤ t ⬝ᵥ S *ᵥ t := by simpa using hS.dotProduct_mulVec_nonneg t.ofLp
  have hs := tendstoInDistribution_gaussian_of_cumulants P (fun n x => ⟪X n x, t⟫)
    (V := (t ⬝ᵥ S *ᵥ t).toNNReal) (hLp t) (hmean t)
    (by simpa only [Real.coe_toNNReal _ ht] using hvar t) (hc t)
  refine ⟨hs.forall_aemeasurable, by fun_prop, ?_⟩
  simpa only [gaussian_projection S hS t, Measure.map_id] using hs.tendsto

end TiltedIsing.Impl.Probability
