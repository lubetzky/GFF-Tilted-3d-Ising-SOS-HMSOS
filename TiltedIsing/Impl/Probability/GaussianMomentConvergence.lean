-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Convergence in law from convergence of Gaussian moments -/

public section

open Filter MeasureTheory ProbabilityTheory Set Complex
open scoped Topology ProbabilityTheory NNReal

namespace TiltedIsing.Impl.Probability

private noncomputable def characteristicTaylor (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (k.factorial : ℂ)⁻¹ * ((t : ℂ) * I) ^ k * (∫ x, x ^ k ∂μ : ℝ)

private theorem characteristicTaylor_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} (hm : MemLp id (n + 1 : ℕ) μ) {t : ℝ} (ht : 0 < t) :
    ‖charFun μ t - characteristicTaylor μ n t‖ ≤
      (∫ x, ‖x‖ ^ (n + 1) ∂μ) * t ^ (n + 1) / n.factorial := by
  have hd : ContDiff ℝ (n + 1 : ℕ) (charFun μ) := contDiff_charFun hm
  have hu := uniqueDiffOn_Icc ht
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hderiv (y : ℝ) (hy : y ∈ Icc 0 t) :
      ‖iteratedDerivWithin (n + 1) (charFun μ) (Icc 0 t) y‖ ≤
        ∫ x, ‖x‖ ^ (n + 1) ∂μ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hd.contDiffAt hy, iteratedDeriv_charFun hm]
    simp only [norm_mul, norm_pow, norm_I, one_pow, one_mul]
    apply norm_integral_le_of_norm_le (by simpa using hm.integrable_norm_pow')
    refine ae_of_all _ fun x => ?_
    simp [norm_pow, ← Complex.ofReal_mul, norm_exp_ofReal_mul_I]
  have hb := taylor_mean_remainder_bound ht.le hd.contDiffOn (right_mem_Icc.mpr ht.le) hderiv
  have he : taylorWithinEval (charFun μ) n (Icc 0 t) 0 t = characteristicTaylor μ n t := by
    unfold characteristicTaylor
    have hm' : MemLp id (n : ℕ) μ := hm.mono_exponent (by exact_mod_cast Nat.le_succ n)
    rw [← taylorWithinEval_charFun_zero hm' t]
    simp only [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hdk : ContDiffAt ℝ k (charFun μ) 0 :=
      hd.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hdk h0, iteratedDerivWithin_univ]
  simpa only [he, sub_zero] using hb

private theorem gaussian_taylor_bound (a t : ℝ) (V : ℝ≥0) (ht : 0 < t) (n : ℕ) :
    (∫ x, ‖x‖ ^ (n + 1) ∂gaussianReal a V) * t ^ (n + 1) / n.factorial ≤
    (∫ x, Real.exp ((3 * t) * x) + Real.exp (-(3 * t) * x) ∂gaussianReal a V) *
      (1 / 2 : ℝ) ^ n := by
  have hpoly : Integrable (fun x : ℝ => ‖x‖ ^ (n + 1)) (gaussianReal a V) :=
    (memLp_id_gaussianReal' (p := (n + 1 : ℕ)) (by simp)).integrable_norm_pow'
  have hexp := (integrable_exp_mul_gaussianReal (μ := a) (v := V) (3 * t)).add
    (integrable_exp_mul_gaussianReal (μ := a) (v := V) (-(3 * t)))
  simp only [← integral_mul_const, ← integral_div]
  apply integral_mono ((hpoly.mul_const _).div_const _) (hexp.mul_const _)
  intro x
  let u := t * ‖x‖
  have hu : 0 ≤ u := mul_nonneg ht.le (norm_nonneg _)
  have hd : u ^ n / n.factorial ≤ Real.exp (2 * u) * (1 / 2 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (2 * u) (by positivity) n)
      (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity)
    rw [mul_pow] at h
    convert h using 1
    have hh : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc
      u ^ n / n.factorial = (2 ^ n * (1 / 2 : ℝ) ^ n) * (u ^ n / n.factorial) := by rw [hh, one_mul]
      _ = _ := by ring
  have hg : Real.exp (3 * u) ≤ Real.exp ((3 * t) * x) + Real.exp (-(3 * t) * x) := by
    rw [show 3 * u = (3 * t) * |x| by rw [show u = t * ‖x‖ by rfl, Real.norm_eq_abs]; ring]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos h]
      rw [mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  calc
    ‖x‖ ^ (n + 1) * t ^ (n + 1) / n.factorial = u * (u ^ n / n.factorial) := by
      rw [show u = t * ‖x‖ from rfl, ← mul_pow, mul_comm ‖x‖, pow_succ]
      ring
    _ ≤ Real.exp u * (Real.exp (2 * u) * (1 / 2 : ℝ) ^ n) :=
      mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)) hd
        (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (3 * u) * (1 / 2 : ℝ) ^ n := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)

private theorem tendsto_charFun_gaussian_of_moments_pos
    (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {a : ℝ} {V : ℝ≥0} (hLp : ∀ i (k : ℕ), MemLp id k (μ i))
    (hm : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂μ i) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal a V)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => charFun (μ i) t) atTop (𝓝 (charFun (gaussianReal a V) t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ∫ x, Real.exp ((3 * t) * x) + Real.exp (-(3 * t) * x) ∂gaussianReal a V
  have hsmall : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.eventually_lt_const (show 0 < ε / 4 by positivity))
  let n := 2 * N + 1
  have hbound : (∫ x, ‖x‖ ^ (n + 1) ∂gaussianReal a V) * t ^ (n + 1) / n.factorial <
      ε / 4 :=
    (gaussian_taylor_bound a t V ht n).trans_lt (hN n (by dsimp [n]; omega))
  have hAbs (x : ℝ) : ‖x‖ ^ (n + 1) = x ^ (n + 1) := by
    rw [Real.norm_eq_abs, show n + 1 = (N + 1) * 2 by dsimp [n]; omega,
      pow_mul, pow_mul, ← abs_pow x (N + 1), sq_abs]
  have hrem : Tendsto (fun i =>
      (∫ x, ‖x‖ ^ (n + 1) ∂μ i) * t ^ (n + 1) / n.factorial) atTop
      (𝓝 ((∫ x, ‖x‖ ^ (n + 1) ∂gaussianReal a V) * t ^ (n + 1) / n.factorial)) := by
    simp_rw [hAbs]
    exact ((hm (n + 1)).mul_const _).div_const _
  have hT : Tendsto (fun i => characteristicTaylor (μ i) n t) atTop
      (𝓝 (characteristicTaylor (gaussianReal a V) n t)) := by
    unfold characteristicTaylor
    exact tendsto_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (hm k)).const_mul _
  filter_upwards [hrem.eventually_lt_const (hbound.trans (by linarith : ε / 4 < ε / 2)),
    (Metric.tendsto_nhds.mp hT) (ε / 4) (by positivity)] with i hri hti
  have hi := (characteristicTaylor_bound (hLp i (n + 1)) ht).trans_lt hri
  have hG := (characteristicTaylor_bound
    (memLp_id_gaussianReal' (p := (n + 1 : ℕ)) (by simp)) ht).trans_lt hbound
  calc
    dist (charFun (μ i) t) (charFun (gaussianReal a V) t) ≤
      dist (charFun (μ i) t) (characteristicTaylor (μ i) n t) +
      dist (characteristicTaylor (μ i) n t) (characteristicTaylor (gaussianReal a V) n t) +
      dist (charFun (gaussianReal a V) t) (characteristicTaylor (gaussianReal a V) n t) := by
        have h₁ := dist_triangle (charFun (μ i) t) (characteristicTaylor (μ i) n t)
          (charFun (gaussianReal a V) t)
        have h₂ := dist_triangle (characteristicTaylor (μ i) n t)
          (characteristicTaylor (gaussianReal a V) n t) (charFun (gaussianReal a V) t)
        rw [dist_comm (characteristicTaylor (gaussianReal a V) n t)] at h₂
        linarith
    _ < ε := by rw [dist_eq_norm, dist_eq_norm (charFun (gaussianReal a V) t)]; linarith

/-- Gaussian moment determinacy in a form that yields convergence of laws.
For each frequency, the Gaussian controls the Taylor remainder via its exponential moments. -/
theorem tendsto_charFun_gaussian_of_moments (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {a : ℝ} {V : ℝ≥0}
    (hLp : ∀ i (k : ℕ), MemLp id k (μ i))
    (hm : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂μ i) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal a V))) (t : ℝ) :
    Tendsto (fun i => charFun (μ i) t) atTop (𝓝 (charFun (gaussianReal a V) t)) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hp := tendsto_charFun_gaussian_of_moments_pos μ hLp hm (neg_pos.mpr ht)
    have h := (Complex.continuous_conj.tendsto _).comp hp
    simpa only [Function.comp_def, ← charFun_neg, neg_neg] using h
  · simp
  · exact tendsto_charFun_gaussian_of_moments_pos μ hLp hm ht

/-- The method of moments for a Gaussian limit on possibly varying probability spaces. -/
theorem tendstoInDistribution_gaussian_of_moments
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ)
    {a : ℝ} {V : ℝ≥0} (hLp : ∀ n (k : ℕ), MemLp (X n) k (P n))
    (hm : ∀ k : ℕ, Tendsto (fun n => ∫ x, X n x ^ k ∂P n) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal a V))) :
    TendstoInDistribution X atTop id P (gaussianReal a V) := by
  have hX (n : ℕ) : AEMeasurable (X n) (P n) := (hLp n 2).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hX measurable_id.aemeasurable fun t => ?_
  rw [Measure.map_id]
  apply tendsto_charFun_gaussian_of_moments (fun n => (P n).map (X n)) _ _ t
  · intro n k
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hX n)).mpr (hLp n k)
  · intro k
    simp_rw [integral_map (hX _) (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ k) _)]
    exact hm k

end TiltedIsing.Impl.Probability
