-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Cancellation of the integrated Hessian of a periodic regularization -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Set

local notation "I" => Icc (-Real.pi) Real.pi

private theorem integral_periodic_fderiv_fst_eq_zero (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) (hper : ∀ t, g (Real.pi,t) = g (-Real.pi,t)) :
    (∫ p in I ×ˢ I, fderiv ℝ g p (1,0)) = 0 := by
  let μ := (volume : Measure ℝ).restrict I
  let F := fun p : ℝ × ℝ => fderiv ℝ g p (1,0)
  have hF : Continuous F := (hg.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const)
  have hi : Integrable F (μ.prod μ) := by
    dsimp [μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hslice (t : ℝ) : (∫ x, F (x,t) ∂μ) = 0 := by
    have hd (x : ℝ) : HasDerivAt (fun u => g (u,t)) (F (x,t)) x :=
      ((hg.differentiable one_ne_zero (x,t)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    have hc : Continuous (fun x => F (x,t)) := hF.comp (continuous_id.prodMk continuous_const)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable (-Real.pi) Real.pi)
    rw [hper, sub_self, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_Icc_eq_integral_Ioc] at hh
    exact hh
  change (∫ p, F p ∂volume.restrict (I ×ˢ I)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ p, F p ∂μ.prod μ) = _
  rw [integral_prod_symm F hi]
  simp_rw [hslice]
  exact integral_zero _ _

private theorem integral_periodic_fderiv_snd_eq_zero (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) (hper : ∀ t, g (t,Real.pi) = g (t,-Real.pi)) :
    (∫ p in I ×ˢ I, fderiv ℝ g p (0,1)) = 0 := by
  let μ := (volume : Measure ℝ).restrict I
  let F := fun p : ℝ × ℝ => fderiv ℝ g p (0,1)
  have hF : Continuous F := (hg.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const)
  have hi : Integrable F (μ.prod μ) := by
    dsimp [μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hslice (t : ℝ) : (∫ x, F (t,x) ∂μ) = 0 := by
    have hd (x : ℝ) : HasDerivAt (fun u => g (t,u)) (F (t,x)) x :=
      ((hg.differentiable one_ne_zero (t,x)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have hc : Continuous (fun x => F (t,x)) := hF.comp (continuous_const.prodMk continuous_id)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable (-Real.pi) Real.pi)
    rw [hper, sub_self, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_Icc_eq_integral_Ioc] at hh
    exact hh
  change (∫ p, F p ∂volume.restrict (I ×ˢ I)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ p, F p ∂μ.prod μ) = _
  rw [integral_prod F hi]
  simp_rw [hslice]
  exact integral_zero _ _

/-- The integral of each Hessian component of a smooth periodic function
over a Fourier fundamental square vanishes. This is the periodic boundary
cancellation used in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`], on a smooth regularization of the
log-dispersion. The estimate on the regularization near the zeros is separate. -/
theorem rgPeriodicHessian_integral_zero (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hper₁ : ∀ x, f (x+(2*Real.pi,0)) = f x)
    (hper₂ : ∀ x, f (x+(0,2*Real.pi)) = f x) (v : ℝ × ℝ) :
    (∫ p in I ×ˢ I, fderiv ℝ (fun x => fderiv ℝ f x v) p (1,0)) = 0 ∧
      (∫ p in I ×ˢ I, fderiv ℝ (fun x => fderiv ℝ f x v) p (0,1)) = 0 := by
  let g := fun x => fderiv ℝ f x v
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hg : ContDiff ℝ 1 g := hfd.clm_apply contDiff_const
  have hderiv (b : ℝ × ℝ) (hp : ∀ x, f (x+b) = f x) (x : ℝ × ℝ) :
      g (x+b) = g x := by
    have h := congrArg (fun F : ℝ × ℝ → ℝ => fderiv ℝ F x)
      (funext hp : (fun y => f (y+b)) = f)
    rw [fderiv_comp_add_right] at h
    exact congrArg (fun A => A v) h
  refine ⟨integral_periodic_fderiv_fst_eq_zero g hg (fun t => ?_),
    integral_periodic_fderiv_snd_eq_zero g hg (fun t => ?_)⟩
  · convert hderiv _ hper₁ (-Real.pi,t) using 2
    ext <;> simp <;> ring
  · convert hderiv _ hper₂ (t,-Real.pi) using 2
    ext <;> simp <;> ring

/-- A quartic regularization of the log dispersion with a smooth positive
logarithm argument at the zeros and a summable far-field error. -/
@[expose] noncomputable def rgQuarticLogRegularization (ε : ℝ) (z : ℂ) : ℝ :=
  Real.log ((Complex.normSq z)^2 + ε^4) / 4

/-- The correction to the unsmoothed logarithm is nonnegative and
decays like the fourth power of the relative regularization radius. -/
theorem rgQuarticLogRegularization_sub_logNorm (ε : ℝ) {z : ℂ} (hz : z ≠ 0) :
    0 ≤ rgQuarticLogRegularization ε z - Real.log ‖z‖ ∧
      rgQuarticLogRegularization ε z - Real.log ‖z‖ ≤ (ε/‖z‖)^4/4 := by
  let t := ‖z‖
  have ht : 0 < t := norm_pos_iff.mpr hz
  have hE : 0 ≤ (ε/t)^4 := by positivity
  have hfactor : (Complex.normSq z)^2 + ε^4 = t^4 * (1+(ε/t)^4) := by
    rw [Complex.normSq_eq_norm_sq]
    change (t^2)^2 + ε^4 = _
    field_simp
    <;> ring
  have heq : rgQuarticLogRegularization ε z - Real.log ‖z‖ =
      Real.log (1+(ε/t)^4) / 4 := by
    unfold rgQuarticLogRegularization
    rw [hfactor, Real.log_mul (by positivity : t^4 ≠ 0)
      (by positivity : 1+(ε/t)^4 ≠ 0), Real.log_pow]
    change (4*Real.log t + Real.log (1+(ε/t)^4))/4 - Real.log t = _
    ring
  rw [heq]
  constructor
  · exact div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  · have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(ε/t)^4)
    linarith

/-- The quartic-regularized dispersion has zero integrated Hessian.
No condition at a zero of the original dispersion is needed. -/
theorem rgQuarticLogRegularization_integral_hessian_zero
    (D : ℝ × ℝ → ℂ) (hD : ContDiff ℝ 2 D)
    (hper₁ : ∀ x, D (x+(2*Real.pi,0)) = D x)
    (hper₂ : ∀ x, D (x+(0,2*Real.pi)) = D x)
    (ε : ℝ) (hε : 0 < ε) (v : ℝ × ℝ) :
    let f := rgQuarticLogRegularization ε ∘ D
    (∫ p in I ×ˢ I, fderiv ℝ (fun x => fderiv ℝ f x v) p (1,0)) = 0 ∧
      (∫ p in I ×ˢ I, fderiv ℝ (fun x => fderiv ℝ f x v) p (0,1)) = 0 := by
  let f := rgQuarticLogRegularization ε ∘ D
  have hre : ContDiff ℝ 2 (fun p => (D p).re) := Complex.reCLM.contDiff.comp hD
  have him : ContDiff ℝ 2 (fun p => (D p).im) := Complex.imCLM.contDiff.comp hD
  have hnorm : ContDiff ℝ 2 (fun p => Complex.normSq (D p)) := by
    simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  have hf : ContDiff ℝ 2 f := by
    have h := (hnorm.pow 2).add (contDiff_const (c := ε^4))
    exact (h.log (fun _ => by positivity)).div_const 4
  exact rgPeriodicHessian_integral_zero f hf
    (fun x => by simp only [f, Function.comp_apply, hper₁ x])
    (fun x => by simp only [f, Function.comp_apply, hper₂ x]) v

end TiltedIsing.Impl.Transfer
