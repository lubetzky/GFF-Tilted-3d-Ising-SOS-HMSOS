-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeInfraredProfile
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-! # The fixed-scale covariance correction for the native profile

§5.4.1 [`sec:infrared-scales`]. The chart and denominator are held fixed at both
profiles. Their difference vanishes on a neighborhood of the shared zero.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory
open scoped ContDiff FourierTransform Topology

/-- The shell between consecutive native low-pass cutoffs on the
same adapted endpoints. -/
@[expose] noncomputable def nativeAdaptedInfraredShell (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  nativeAdaptedInfraredCutoff D j q - nativeAdaptedInfraredCutoff D (j+1) q

/-- The correction changes the scaled low-pass profile at the initial
infrared band while retaining the same two-zero dispersion. -/
@[expose] noncomputable def nativeAdaptedOuterCorrectionSymbol (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((nativeAdaptedInfraredCutoff D 0 q - adaptedInfraredCutoff D 0 q : ℝ) : ℂ) /
    localDispersion D.shell flavor q

/-- The correction symbol is smooth with support in the initial
adapted chart, separated from the zero of the same denominator. -/
theorem nativeAdaptedOuterCorrectionSymbol_regular (D : AdaptedInfraredCutoffData) (flavor : Fin 2) :
    ContDiff ℝ ∞ (nativeAdaptedOuterCorrectionSymbol D flavor) ∧
    HasCompactSupport (nativeAdaptedOuterCorrectionSymbol D flavor) := by
  let s := D.shell.dStar.val
  let L := D.A.toContinuousLinearMap.comp
    (s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))
  let R := 2 * s * ‖D.A.symm.toContinuousLinearMap‖
  have hs : 0 < s := D.shell.dStar.property
  have hL (q : ℝ × ℝ) : L q = D.A ((infraredScale D.shell 0)⁻¹ • q) := by
    simp [L,s,infraredScale]
  have hnear (q : ℝ × ℝ) (hq : momentumNorm (L q) < 1) :
      nativeAdaptedOuterCorrectionSymbol D flavor q = 0 := by
    rw [hL] at hq
    simp only [nativeAdaptedOuterCorrectionSymbol,
      (nativeAdaptedInfraredCutoff_spec D 0).2.1 q hq.le, adaptedInfraredCutoff,
      D.shell.chi_one _ hq.le, sub_self, Complex.ofReal_zero, zero_div]
  have hfar (q : ℝ × ℝ) (hq : R < ‖q‖) :
      nativeAdaptedOuterCorrectionSymbol D flavor q = 0 := by
    have hqrec : q = s • D.A.symm (L q) := by
      rw [hL]
      simp [infraredScale,s,smul_smul, hs.ne']
    have hnorm : ‖q‖ ≤ s * ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (L q) := by
      calc
        ‖q‖ = ‖s • D.A.symm (L q)‖ := congrArg norm hqrec
        _ = s * ‖D.A.symm (L q)‖ := by rw [norm_smul,Real.norm_of_nonneg hs.le]
        _ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * ‖L q‖) :=
          mul_le_mul_of_nonneg_left (D.A.symm.toContinuousLinearMap.le_opNorm (L q)) hs.le
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact momentumProductNorm_le _
    have hz : 2 ≤ momentumNorm (L q) := by
      by_contra! h
      have hb := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ s * ‖D.A.symm.toContinuousLinearMap‖)
      dsimp only [R] at hq
      linarith
    rw [hL] at hz
    simp only [nativeAdaptedOuterCorrectionSymbol,
      (nativeAdaptedInfraredCutoff_spec D 0).2.2 q hz, adaptedInfraredCutoff,
      D.shell.chi_zero _ hz, sub_self, Complex.ofReal_zero, zero_div]
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases h₁ : momentumNorm (L q) < 1
    · apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
      have ho : IsOpen {p : ℝ × ℝ | momentumNorm (L p) < 1} :=
        isOpen_lt (by fun_prop [momentumNorm]) continuous_const
      filter_upwards [ho.mem_nhds h₁] with p hp
      exact hnear p hp
    by_cases h₂ : R < ‖q‖
    · apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
      have ho : IsOpen {p : ℝ × ℝ | R < ‖p‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds h₂] with p hp
      exact hfar p hp
    have hq : q ≠ 0 := by
      rintro rfl
      apply h₁
      simp [momentumNorm]
    have hR : R < shellLocalRadius D.shell.toShellDispersionData flavor :=
      D.adapted_chart_margin.trans_le (by fin_cases flavor <;> simp)
    have hball : q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius D.shell.toShellDispersionData flavor) := by
      simpa only [Metric.mem_ball, dist_zero_right] using (le_of_not_gt h₂).trans_lt hR
    have hspec := shellLocalRadius_spec D.shell.toShellDispersionData flavor
    have hnorm : 0 < momentumNorm q := by
      apply (lt_of_lt_of_le (norm_pos_iff.mpr hq) (momentumProductNorm_le _))
    have hdisp : localDispersion D.shell flavor q ≠ 0 := by
      have hpos := (mul_pos hspec.2.1 hnorm).trans_le (hspec.2.2 q hball).1
      exact norm_pos_iff.mp hpos
    have hds : ContDiff ℝ ∞ (localDispersion D.shell flavor) :=
      D.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
    have hlegacy : ContDiff ℝ ∞ (adaptedInfraredCutoff D 0) := by
      have he : adaptedInfraredCutoff D 0 = D.shell.chi ∘ L :=
        funext (fun p => (congrArg D.shell.chi (hL p)).symm)
      rw [he]
      exact D.shell.chi_gevreyTwo.1.comp L.contDiff
    let numerator (p : ℝ × ℝ) : ℂ :=
      ((nativeAdaptedInfraredCutoff D 0 p - adaptedInfraredCutoff D 0 p : ℝ) : ℂ)
    have hnum : ContDiff ℝ ∞ numerator :=
      Complex.ofRealCLM.contDiff.comp ((nativeAdaptedInfraredCutoff_spec D 0).1.sub hlegacy)
    have hquot : nativeAdaptedOuterCorrectionSymbol D flavor =
        fun p => numerator p * (localDispersion D.shell flavor p)⁻¹ := by
      funext p
      unfold nativeAdaptedOuterCorrectionSymbol numerator
      exact div_eq_mul_inv _ _
    rw [hquot]
    exact hnum.contDiffAt.mul (hds.contDiffAt.inv hdisp)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
    intro q hq
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hq (hfar q h))

/-- The fixed-scale correction is smooth in position space. -/
theorem nativeAdaptedOuterCorrection_contDiff (D : AdaptedInfraredCutoffData) (flavor : Fin 2) :
    ContDiff ℝ ∞ (shellInverseFourierInterpolation (nativeAdaptedOuterCorrectionSymbol D flavor)) := by
  let f := nativeAdaptedOuterCorrectionSymbol D flavor
  obtain ⟨hf,hcompact⟩ := nativeAdaptedOuterCorrectionSymbol_regular D flavor
  have hmom (n : ℕ) : Integrable (fun q : ℝ × ℝ => ‖q‖ ^ n * ‖f q‖) :=
    ((continuous_norm.pow n).mul hf.continuous.norm).integrable_of_hasCompactSupport
      (hcompact.norm.mul_left)
  have hFT : ContDiff ℝ ∞
      (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f) :=
    VectorFourier.contDiff_fourierIntegral (L := momentumPairingCLM)
      (fun n _ => hmom n)
  have hscale : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))) := by
    fun_prop
  change ContDiff ℝ ∞ (shellInverseFourierInterpolation f)
  rw [show shellInverseFourierInterpolation f = fun x =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ f (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) from
    funext (shellInverseFourierInterpolation_eq_scaledFourierIntegral f)]
  exact (hFT.comp hscale).const_smul _

/-- The initial native cutoff correction is bounded uniformly over
both endpoint displacements and flavors at the fixed chart. -/
theorem nativeAdaptedOuterCorrection_uniformBound (D : AdaptedInfraredCutoffData) :
    ∃ C > 0, ∀ flavor x y,
      ‖shellInverseFourierInterpolation (nativeAdaptedOuterCorrectionSymbol D flavor) (x-y)‖ ≤ C := by
  let I (flavor : Fin 2) := ∫ q : ℝ × ℝ, ‖nativeAdaptedOuterCorrectionSymbol D flavor q‖
  let N := ((2 * Real.pi)^2 : ℝ)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let C := 1 + N * max (I 0) (I 1)
  have hI (flavor : Fin 2) : 0 ≤ I flavor := integral_nonneg (fun _ => norm_nonneg _)
  have hmax : 0 ≤ max (I 0) (I 1) := (hI 0).trans (le_max_left _ _)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro flavor x y
  have hb : I flavor ≤ max (I 0) (I 1) := by
    fin_cases flavor
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul,
    Real.norm_eq_abs, abs_of_pos hN]
  apply (mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
    (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂
    (nativeAdaptedOuterCorrectionSymbol D flavor) _) hN.le).trans
  exact (mul_le_mul_of_nonneg_left hb hN.le).trans (le_add_of_nonneg_left zero_le_one)

end TiltedIsing.Impl.RG.Weak51

