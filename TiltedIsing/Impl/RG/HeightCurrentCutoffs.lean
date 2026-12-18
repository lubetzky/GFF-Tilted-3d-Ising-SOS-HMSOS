-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentScaling
public import TiltedIsing.Impl.RG.HeightCurrentLimitIngredients
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Annular approximation of a zero-mean Schwartz test (the proof of Theorem 5.58 [`thm:dimer-height-gff`]) -/

@[expose] public section

open Filter MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff FourierTransform SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem realSchwartz_of_conjSpectrum (s : 𝓢(Plane, ℂ))
    (hs : ∀ p, s (-p) = star (s p)) :
    ∃ F : 𝓢(Plane, ℝ), ∀ p, packet10TestSpectrum F p = s p := by
  let A := packet10InverseMomentumCLM s
  let F := SchwartzMap.postcompCLM Complex.reCLM A
  have hF (x : Plane) : (F x : ℂ) = A x := by
    change ((A x).re : ℂ) = A x
    have h := packet10InverseMomentum_star s hs x
    rw [← packet10InverseMomentumCLM_apply] at h
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im h
      rw [Complex.star_def, Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  refine ⟨F, fun p => ?_⟩
  rw [packet10TestSpectrum_apply, logKernelFourierTransform_eq_mathlib, funext hF,
    ← SchwartzMap.fourier_coe]
  change (𝓕 ((fourierCLE ℂ (𝓢(Plane, ℂ))).symm
      (s.compCLMOfContinuousLinearEquiv ℂ _)) : 𝓢(Plane, ℂ)) _ = _
  rw [fourierCLE_symm_apply, fourier_fourierInv_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change s ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • p)) = s p
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Smooth even cutoffs away from zero exhaust the spectrum of a real Schwartz test, with each
truncated spectrum represented by an actual real Schwartz test. -/
theorem packet10_exists_annularCutoffs (F : 𝓢(Plane, ℝ)) :
    ∃ (χ : ℕ → Plane → ℝ) (Fcut : ℕ → 𝓢(Plane, ℝ)),
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n p, χ n (-p) = χ n p) ∧
      (∀ n p, χ n p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1)) ∧
      (∀ n p, packet10TestSpectrum (Fcut n) p = (χ n p : ℂ) * packet10TestSpectrum F p) ∧
      (∀ n, ∃ ε R : ℝ, 0 < ε ∧ ε < R ∧
        tsupport (logKernelFourierTransform (Fcut n)) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) := by
  let d (n : ℕ) := (n : ℝ) + 1
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let L (n : ℕ) : ContDiffBump (0 : Plane) :=
    ⟨(d n)⁻¹, 2 * (d n)⁻¹, inv_pos.mpr (hd n), by linarith [inv_pos.mpr (hd n)]⟩
  let U (n : ℕ) : ContDiffBump (0 : Plane) :=
    ⟨d n, d n + 1, hd n, by linarith⟩
  let χ (n : ℕ) (p : Plane) := U n p * (1 - L n p)
  have hχ (n) : ContDiff ℝ ∞ (χ n) := (U n).contDiff.mul (contDiff_const.sub (L n).contDiff)
  have hχeven (n) (p : Plane) : χ n (-p) = χ n p := by simp [χ, ContDiffBump.neg]
  have hχrange (n) (p : Plane) : χ n p ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (U n).nonneg (sub_nonneg.mpr (L n).le_one),
      mul_le_one₀ (U n).le_one (sub_nonneg.mpr (L n).le_one) (sub_le_self _ (L n).nonneg)⟩
  have hχlim (p : Plane) (hp : p ≠ 0) : Tendsto (fun n => χ n p) atTop (𝓝 1) := by
    have hdt : Tendsto d atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp [d]; linarith)
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have hlo : ∀ᶠ n in atTop, 2 * (d n)⁻¹ ≤ ‖p‖ :=
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdt) :
        Tendsto (fun n => 2 * (d n)⁻¹) atTop (𝓝 (2 * 0))).eventually
          (eventually_le_nhds (by simpa using norm_pos_iff.mpr hp))
    have hhi : ∀ᶠ n in atTop, ‖p‖ ≤ d n := hdt.eventually (eventually_ge_atTop ‖p‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlo, hhi] with n hnlow hnhigh
    have hU : U n p = 1 := (U n).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnhigh)
    have hL : L n p = 0 := by
      apply Function.notMem_support.mp
      simpa [(L n).support_eq, Metric.mem_ball, dist_zero_right, not_lt] using hnlow
    simp [χ, hU, hL]
  let g (n : ℕ) (p : Plane) := (χ n p : ℂ) * packet10TestSpectrum F p
  let K (n : ℕ) : Set Plane := {p | (d n)⁻¹ ≤ ‖p‖ ∧ ‖p‖ ≤ d n + 1}
  have hKclosed (n) : IsClosed (K n) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hKcompact (n) : IsCompact (K n) :=
    (isCompact_closedBall (0 : Plane) (d n + 1)).of_isClosed_subset (hKclosed n)
      (fun p hp => mem_closedBall_zero_iff.mpr hp.2)
  have hg (n) : Function.support (g n) ⊆ K n := by
    intro p hp
    have hc : χ n p ≠ 0 := by
      intro h
      exact hp (by simp [g, h])
    constructor
    · by_contra hn
      have hlo : L n p = 1 := (L n).one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (lt_of_not_ge hn).le)
      exact hc (by simp [χ, hlo])
    · by_contra hn
      have hhi : U n p = 0 := by
        apply Function.notMem_support.mp
        simpa [(U n).support_eq, Metric.mem_ball, dist_zero_right, not_lt] using (lt_of_not_ge hn).le
      exact hc (by simp [χ, hhi])
  let s (n : ℕ) : 𝓢(Plane, ℂ) :=
    (HasCompactSupport.of_support_subset_isCompact (hKcompact n) (hg n)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp (hχ n)).mul (packet10TestSpectrum F).smooth')
  have hsym (n) (p : Plane) : s n (-p) = star (s n p) := by
    change g n (-p) = star (g n p)
    simp only [g, hχeven, packet10TestSpectrum_apply, logKernelFourierTransform_neg,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    exact mul_comm _ _
  choose Fcut hFcut using fun n => realSchwartz_of_conjSpectrum (s n) (hsym n)
  refine ⟨χ, Fcut, hχ, hχeven, hχrange, hχlim, hFcut, fun n => ?_⟩
  refine ⟨(d n)⁻¹, d n + 1, inv_pos.mpr (hd n), ?_, ?_⟩
  · have hdn : 1 ≤ d n := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hInv : (d n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdn
    linarith
  · rw [← funext (packet10TestSpectrum_apply (Fcut n)), funext (hFcut n)]
    exact closure_minimal (hg n) (hKclosed n)

/-- For the actual real annular approximants, the double-limit mean-square error vanishes. -/
theorem packet10_annularApproximation_of_packet8
    (ν : StationaryErgodicLozengeLaw) (A : Plane ≃ₗ[ℝ] Plane)
    (hP8 : Packet10HeightCovarianceAt ν A) (F : 𝓢(Plane, ℝ)) (hF : (∫ u, F u) = 0) :
    ∃ Fcut : ℕ → 𝓢(Plane, ℝ),
      (∀ n, ∃ ε R : ℝ, 0 < ε ∧ ε < R ∧
        tsupport (logKernelFourierTransform (Fcut n)) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) ∧
      Tendsto (fun n => Filter.limsup (fun k : ℕ+ => ∫ h,
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
          (⇑(F - Fcut n : 𝓢(Plane, ℝ))) h ^ 2 ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨χ, Fcut, hχ, _, hχrange, hχlim, hcut, hann⟩ := packet10_exists_annularCutoffs F
  exact ⟨Fcut, hann, packet10_cutoff_meanSquare_limsup_of_spectrum ν A hP8 F Fcut hF χ
    (fun n => (hχ n).continuous.measurable) hχrange hχlim hcut⟩

/-- The variances of the annular approximants converge to the uncut variance with the same
quadratic symbol and amplitude. -/
theorem packet10_cutoff_variance_tendsto
    (aStar : ℝ) (A : Plane ≃ₗ[ℝ] Plane)
    (F : 𝓢(Plane, ℝ)) (Fcut : ℕ → 𝓢(Plane, ℝ)) (hF : (∫ u, F u) = 0)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hχrange : ∀ n p, χ n p ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1))
    (hcut : ∀ n p, packet10TestSpectrum (Fcut n) p = (χ n p : ℂ) * packet10TestSpectrum F p) :
    Tendsto (fun n => (diagonalHeightFourierCovariance aStar A (Fcut n) (Fcut n)).re)
      atTop (𝓝 (diagonalHeightFourierCovariance aStar A F F).re) := by
  let f := packet10TestSpectrum F
  let E : Plane → ℝ := fun p => ‖f p‖ ^ 2 / ‖A p‖ ^ 2
  have hzero : f 0 = 0 := by
    rw [show f = packet10TestSpectrum F by rfl, packet10TestSpectrum_apply,
      logKernelFourierTransform_zero, hF, Complex.ofReal_zero]
  have hi : Integrable E := packet10_fourierEnergy_integrable A f hzero
  have hA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hmeas : Measurable E := (f.continuous.norm.measurable.pow_const 2).div
    (hA.norm.measurable.pow_const 2)
  have hT : Tendsto (fun n => ∫ p : Plane, χ n p ^ 2 * E p) atTop (𝓝 (∫ p : Plane, E p)) := by
    refine tendsto_integral_of_dominated_convergence E ?_ hi ?_ ?_
    · intro n
      exact (((hχ n).pow_const 2).mul hmeas).aestronglyMeasurable
    · intro n
      filter_upwards with p
      have hEp : 0 ≤ E p := by dsimp [E]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hEp)]
      have hh := pow_le_pow_left₀ (hχrange n p).1 (hχrange n p).2 2
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hh hEp
    · filter_upwards with p
      by_cases hp : p = 0
      · simp [hp, E]
      · simpa using ((hχlim p hp).pow 2).mul_const (E p)
  have hE (G : 𝓢(Plane, ℝ)) (u : Plane → ℝ)
      (hu : ∀ p, logKernelFourierTransform G p = (u p : ℂ) * f p) :
      (diagonalHeightFourierCovariance aStar A G G).re =
        aStar * (∫ p, u p ^ 2 * E p) / ((2 * Real.pi) ^ 2) := by
    unfold diagonalHeightFourierCovariance
    have he (p : Plane) : logKernelFourierTransform G p * conj (logKernelFourierTransform G p) /
        (‖A p‖ ^ 2 : ℝ) = ((u p ^ 2 * E p : ℝ) : ℂ) := by
      rw [hu, map_mul, Complex.conj_ofReal]
      dsimp only [E]
      push_cast
      rw [show ((u p : ℂ) * f p) * ((u p : ℂ) * conj (f p)) =
        (u p : ℂ) ^ 2 * (f p * conj (f p)) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_div_assoc]
      push_cast
      rfl
    simp_rw [he, integral_complex_ofReal]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hEnc (n : ℕ) := hE (Fcut n) (χ n)
    (fun p => (packet10TestSpectrum_apply _ p).symm.trans (hcut n p))
  simp_rw [hEnc]
  rw [hE F (fun _ => 1) (fun p => by simp [f, packet10TestSpectrum_apply])]
  simp only [one_pow, one_mul]
  exact (tendsto_const_nhds.mul hT).div_const _

end TiltedIsing.Impl.RG.Weak51
