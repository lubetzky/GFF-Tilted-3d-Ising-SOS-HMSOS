-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.CumulantMoments
public import TiltedIsing.Impl.Probability.GaussianMomentConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic

/-! # Scalar Gaussian convergence from cumulants

See the proof of Theorem 5.58 [`thm:dimer-height-gff`]. The laws and sample spaces may
vary with the index. The real limiting mean and nonnegative limiting variance
are fixed before the convergence hypotheses. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology NNReal

namespace TiltedIsing.Impl.Probability

section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} {a : ℝ}

/-- Vanishing variance and mean convergence give convergence in mean square, even when the
sample spaces vary. -/
theorem tendsto_meanSquare_of_tendsto_mean_of_tendsto_variance_zero
    (hLp : ∀ n, MemLp (X n) 2 (P n))
    (hmean : Tendsto (fun n => ∫ x, X n x ∂P n) atTop (𝓝 a))
    (hvar : Tendsto (fun n => Var[X n; P n]) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (X n x - a) ^ 2 ∂P n) atTop (𝓝 0) := by
  have hshift (n : ℕ) : (∫ x, (X n x - a) ^ 2 ∂P n) =
      Var[X n; P n] + ((∫ x, X n x ∂P n) - a) ^ 2 := by
    have hs : MemLp (fun x => X n x - a) 2 (P n) := (hLp n).sub (memLp_const a)
    rw [← variance_sub_const (hLp n).aestronglyMeasurable a,
      variance_eq_sub hs, integral_sub ((hLp n).integrable one_le_two)
        (integrable_const _)]
    simp [Pi.pow_apply]
  simp_rw [hshift]
  simpa using hvar.add ((hmean.sub_const a).pow 2)

private theorem integral_norm_le_sqrt_secondMoment {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hJ : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).map_integral_le
      (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
      (hf.integrable one_le_two).norm hf.integrable_norm_pow'
  rw [show (fun x => ‖f x‖ ^ 2) = fun x => f x ^ 2 by
    funext x; rw [Real.norm_eq_abs, sq_abs]] at hJ
  exact Real.le_sqrt_of_sq_le hJ

private theorem charFun_map_sub_dirac_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} (hf : MemLp f 2 μ)
    (a t : ℝ) : ‖charFun (μ.map f) t - charFun (Measure.dirac a) t‖ ≤
      |t| * Real.sqrt (∫ x, (f x - a) ^ 2 ∂μ) := by
  rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop), charFun_apply_real,
    integral_dirac]
  have hconst : (∫ _ : S, Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) ∂μ) =
      Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) := by simp
  rw [← hconst]
  rw [← integral_sub]
  · have hs : MemLp (fun x => f x - a) 2 μ := hf.sub (memLp_const a)
    refine (norm_integral_le_of_norm_le ((hs.integrable one_le_two).norm.const_mul |t|)
      (ae_of_all _ fun x => ?_)).trans ?_
    · have he : Complex.exp ((t : ℂ) * (f x : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) *
            (Complex.exp (Complex.I * ((t * (f x - a) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        push_cast
        congr 2
        ring
      rw [he, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc
        _ ≤ ‖t * (f x - a)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |t| * ‖f x - a‖ := by rw [norm_mul, Real.norm_eq_abs t]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_secondMoment hs)
        (abs_nonneg t)
  · have he : Continuous fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) := by
      fun_prop
    apply Integrable.of_bound (C := 1)
      (he.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    simp only [Function.comp_apply, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_rfl]
  · exact integrable_const _

/-- A mean-square limit at a deterministic point is also a limit in law for varying spaces. -/
theorem tendstoInDistribution_dirac_of_tendsto_meanSquare
    (hLp : ∀ n, MemLp (X n) 2 (P n))
    (hL2 : Tendsto (fun n => ∫ x, (X n x - a) ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id P (Measure.dirac a) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hLp n).aemeasurable)
    measurable_id.aemeasurable fun t => ?_
  rw [Measure.map_id, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => |t| * Real.sqrt (∫ x, (X n x - a) ^ 2 ∂P n)) atTop
      (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hL2).const_mul |t|
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => charFun_map_sub_dirac_bound (hLp n) a t) hb

end

/-- A sequence with all moments finite, convergent mean and variance, and vanishing higher
cumulants converges to the Gaussian with that mean and variance. The zero-variance case follows
from convergence in mean square. In particular, a mean tending to zero gives a centred limit. -/
theorem tendstoInDistribution_gaussian_of_cumulants
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ)
    {a : ℝ} {V : ℝ≥0} (hLp : ∀ n (k : ℕ), MemLp (X n) k (P n))
    (hmean : Tendsto (fun n => ∫ x, X n x ∂P n) atTop (𝓝 a))
    (hvar : Tendsto (fun n => Var[X n; P n]) atTop (𝓝 (V : ℝ)))
    (hc : ∀ k ≥ 3, Tendsto (fun n => realCumulant (P n) (X n) k) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id P (gaussianReal a V) := by
  by_cases hV : V = 0
  · subst V
    have hd := tendstoInDistribution_dirac_of_tendsto_meanSquare (fun n => hLp n 2)
      (tendsto_meanSquare_of_tendsto_mean_of_tendsto_variance_zero (fun n => hLp n 2) hmean hvar)
    refine ⟨hd.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hq : (⟨(gaussianReal a 0).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(Measure.dirac a).map id, inferInstance⟩ :=
      Subtype.ext (show (gaussianReal a 0).map id = (Measure.dirac a).map id by
        rw [gaussianReal_zero_var])
    rw [hq]
    exact hd.tendsto
  · exact tendstoInDistribution_gaussian_of_moments P X hLp
      (tendsto_moments_gaussian_of_cumulants P X (fun n => hLp n 2) hmean hvar hc)

end TiltedIsing.Impl.Probability
