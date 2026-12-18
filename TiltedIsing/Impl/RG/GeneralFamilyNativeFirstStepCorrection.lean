-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeFirstStepChart
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-! # The fixed-scale correction from the first slow region to (C.3)

§5.4.1 [`sec:infrared-scales`]. The numerator subtracts the native cutoff from the
original first-step bump at each zero. The denominator is the same
first-step liquid symbol in the same local coordinate.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory Lozenge Dimers
open scoped ContDiff FourierTransform Topology

/-- The parallel (C.3) shell covariance on the first-step dispersion.
The displacement is in the local coordinates of the specified flavor. -/
@[expose] noncomputable def nativeFirstStepShellCovariance (A : AdaptedInfraredCutoffData)
    (j : ℕ) (i : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation
    (fun q => (nativeAdaptedInfraredShell A j q : ℂ) / localDispersion A.shell i q) x

/-- The removed part of the first slow covariance in the chart of one
Fermi point, before the common endpoint phase. -/
@[expose] noncomputable def nativeFirstStepCorrectionSymbol (d : ℝ)
    (A : AdaptedInfraredCutoffData) (i : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((firstParametersBump d 0 q - nativeAdaptedInfraredCutoff A 0 q : ℝ) : ℂ) /
    localDispersion A.shell i q

/-- Both terms of the correction use the same endpoint and denominator. -/
theorem nativeFirstStepCorrectionSymbol_eq_sub (d : ℝ)
    (A : AdaptedInfraredCutoffData) (i : Fin 2) (q : ℝ × ℝ) :
    nativeFirstStepCorrectionSymbol d A i q =
      (firstParametersBump d (A.shell.p i) (A.shell.p i + q) : ℂ) / localDispersion A.shell i q -
        (nativeAdaptedInfraredCutoff A 0 q : ℂ) / localDispersion A.shell i q := by
  have h : firstParametersBump d (A.shell.p i) (A.shell.p i + q) =
      firstParametersBump d 0 q := by
    simp only [firstParametersBump, add_sub_cancel_left, sub_zero]
  rw [h, nativeFirstStepCorrectionSymbol, Complex.ofReal_sub, sub_div]

private theorem nativeCorrection_denominator_ne_zero
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (i : Fin 2) (q : ℝ × ℝ) (hqn : q ≠ 0) (hq : ‖q‖ ≤ 2*d) :
    localDispersion A.shell i q ≠ 0 := by
  have hp (j : Fin 2) : ‖A.shell.p j‖ ≤ max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ := by
    fin_cases j
    · change ‖A.shell.p 0‖ ≤ _
      rw [hp₀]
      exact le_max_left _ _
    · change ‖A.shell.p 1‖ ≤ _
      rw [hp₁]
      exact le_max_right _ _
  let k := A.shell.p i + q
  have hkn : ‖k‖ < Real.pi :=
    (norm_add_le _ _).trans_lt (by linarith [hp i])
  have hsq : k ∈ momentumSquare := by
    have h₁ := (norm_fst_le k).trans hkn.le
    have h₂ := (norm_snd_le k).trans hkn.le
    exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩
  intro hh
  change A.shell.D k = 0 at hh
  rw [hD] at hh
  rcases (kasteleynSymbol_zero_iff_liquidRoots w k hsq).1 hh with he | he
  · fin_cases i
    · exact hqn (by simpa [k,hp₀] using he)
    · have hq' : q = liquidRootPlus w - liquidRootMinus w := by
        rw [← he]
        simp [k,hp₁]
      rw [hq'] at hq
      linarith
  · fin_cases i
    · have hq' : q = liquidRootMinus w - liquidRootPlus w := by
        rw [← he]
        simp [k,hp₀]
      rw [hq',norm_sub_rev] at hq
      linarith
    · exact hqn (by simpa [k,hp₁] using he)

/-- The first-step bump minus the native cutoff is supported away from the
zero in the chart of this flavor. -/
theorem nativeFirstStepCorrectionSymbol_regular
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ ≤ d) (i : Fin 2) :
    ContDiff ℝ ∞ (nativeFirstStepCorrectionSymbol d A i) ∧
    HasCompactSupport (nativeFirstStepCorrectionSymbol d A i) := by
  let L (q : ℝ × ℝ) := A.A ((infraredScale A.shell 0)⁻¹ • q)
  have hfar (q : ℝ × ℝ) (hq : 2*d < ‖q‖) : nativeFirstStepCorrectionSymbol d A i q = 0 := by
    have hn : nativeAdaptedInfraredCutoff A 0 q = 0 := by
      by_contra! h
      linarith [nativeAdaptedInfraredCutoff_inside_of_radius A d hmargin 0 q h]
    have hζ := firstParametersBump_zero d hd 0 q (by
      rw [sub_zero]
      exact hq.le.trans (momentumProductNorm_le q))
    simp only [nativeFirstStepCorrectionSymbol,hζ,hn,sub_self,Complex.ofReal_zero,zero_div]
  have hz (q : ℝ × ℝ) (h₁ : momentumNorm q < d) (h₂ : momentumNorm (L q) < 1) :
      nativeFirstStepCorrectionSymbol d A i q = 0 := by
    have hζ := firstParametersBump_one d hd 0 q (by simpa only [sub_zero] using h₁.le)
    simp only [nativeFirstStepCorrectionSymbol,hζ,
      (nativeAdaptedInfraredCutoff_spec A 0).2.1 q h₂.le,sub_self,Complex.ofReal_zero,zero_div]
  have hlocal := nativeCorrection_denominator_ne_zero w d hd hboundary hsep A hD hp₀ hp₁ i
  refine ⟨?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hz₀ : q = 0
    · subst q
      apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
      have h₁ : IsOpen {p : ℝ × ℝ | momentumNorm p < d} :=
        isOpen_lt (by fun_prop [momentumNorm]) continuous_const
      have hL : Continuous L := by
        let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (infraredScale A.shell 0)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
        have he : L = A.A ∘ S := by
          funext p
          simp [L,S]
        rw [he]
        exact A.A.continuous.comp S.continuous
      have hN : Continuous momentumNorm := by fun_prop [momentumNorm]
      have h₂ : IsOpen {p : ℝ × ℝ | momentumNorm (L p) < 1} :=
        isOpen_lt (hN.comp hL) continuous_const
      filter_upwards [h₁.mem_nhds (by simpa [momentumNorm] using hd),
        h₂.mem_nhds (by simp [L,momentumNorm])] with p hp₁' hp₂'
      exact hz p hp₁' hp₂'
    by_cases hbig : 2*d < ‖q‖
    · apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
      have ho : IsOpen {p : ℝ × ℝ | 2*d < ‖p‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds hbig] with p hp
      exact hfar p hp
    let numerator (p : ℝ × ℝ) : ℂ :=
      ((firstParametersBump d 0 p - nativeAdaptedInfraredCutoff A 0 p : ℝ) : ℂ)
    have hnum : ContDiff ℝ ∞ numerator := Complex.ofRealCLM.contDiff.comp
      ((firstParametersBump_contDiff d 0).sub (nativeAdaptedInfraredCutoff_spec A 0).1)
    have hdisp : ContDiff ℝ ∞ (localDispersion A.shell i) :=
      A.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
    rw [show nativeFirstStepCorrectionSymbol d A i =
        fun p => numerator p * (localDispersion A.shell i p)⁻¹ from funext fun p =>
      div_eq_mul_inv _ _]
    exact hnum.contDiffAt.mul (hdisp.contDiffAt.inv (hlocal q hz₀ (le_of_not_gt hbig)))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (2*d))
    intro q hq
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hq (hfar q h))

/-- A compact annulus contains the cutoff difference before division.
The same closed annulus has a strictly positive dispersion floor for both
flavors at this fixed scale. §5.4.1 [`sec:infrared-scales`]. -/
theorem nativeFirstStepCorrection_annulus
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ ≤ d) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧
      Function.support (fun q => firstParametersBump d 0 q - nativeAdaptedInfraredCutoff A 0 q) ⊆
        {q : ℝ × ℝ | r ≤ ‖q‖ ∧ ‖q‖ ≤ 2*d} ∧
      ∀ i q, r ≤ ‖q‖ → ‖q‖ ≤ 2*d → m ≤ ‖localDispersion A.shell i q‖ := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (infraredScale A.shell 0)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let L (q : ℝ × ℝ) := A.A (S q)
  have hL : Continuous L := A.A.continuous.comp S.continuous
  have hN : Continuous momentumNorm := by fun_prop [momentumNorm]
  let U := {q : ℝ × ℝ | momentumNorm q < d} ∩ {q : ℝ × ℝ | momentumNorm (L q) < 1}
  have hU : IsOpen U := (isOpen_lt hN continuous_const).inter (isOpen_lt (hN.comp hL) continuous_const)
  have h0 : (0 : ℝ × ℝ) ∈ U := by simp [U,L,S,momentumNorm,hd]
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let E := {q : ℝ × ℝ | r ≤ ‖q‖ ∧ ‖q‖ ≤ 2*d}
  have hCompact : IsCompact E := by
    have hc : IsClosed {q : ℝ × ℝ | r ≤ ‖q‖} := isClosed_le continuous_const continuous_norm
    have he : E = Metric.closedBall (0 : ℝ × ℝ) (2*d) ∩ {q : ℝ × ℝ | r ≤ ‖q‖} := by
      ext q
      simp [E,Metric.mem_closedBall,dist_zero_right,and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right hc
  have hDisp (i : Fin 2) : Continuous (fun q => ‖localDispersion A.shell i q‖) :=
    (A.shell.D_gevreyTwo.1.continuous.comp (continuous_const.add continuous_id)).norm
  have hFloor (i : Fin 2) : ∃ m > 0, ∀ q ∈ E, m ≤ ‖localDispersion A.shell i q‖ := by
    apply hCompact.exists_forall_le' (hDisp i).continuousOn
    intro q hq
    exact norm_pos_iff.mpr (nativeCorrection_denominator_ne_zero w d hd hboundary hsep A hD
      hp₀ hp₁ i q (by intro h; subst q; exact hr.not_ge (by simpa using hq.1)) hq.2)
  obtain ⟨m₀,hm₀,h₀⟩ := hFloor 0
  obtain ⟨m₁,hm₁,h₁⟩ := hFloor 1
  refine ⟨r,min m₀ m₁,hr,lt_min hm₀ hm₁,?_,?_⟩
  · intro q hq
    change firstParametersBump d 0 q - nativeAdaptedInfraredCutoff A 0 q ≠ 0 at hq
    constructor
    · by_contra! hn
      have hqU := hball (show q ∈ Metric.ball 0 r by
        rw [Metric.mem_ball,dist_zero_right]
        exact hn)
      have h₁q : momentumNorm q < d := hqU.1
      have h₂q : momentumNorm (A.A ((infraredScale A.shell 0)⁻¹ • q)) < 1 := hqU.2
      have hζ := firstParametersBump_one d hd 0 q (by simpa only [sub_zero] using h₁q.le)
      exact hq (by rw [hζ,(nativeAdaptedInfraredCutoff_spec A 0).2.1 q h₂q.le,sub_self])
    · by_contra! hn
      have hζ := firstParametersBump_zero d hd 0 q (by
        rw [sub_zero]
        exact hn.le.trans (momentumProductNorm_le q))
      have hn' : nativeAdaptedInfraredCutoff A 0 q = 0 := by
        by_contra h
        linarith [nativeAdaptedInfraredCutoff_inside_of_radius A d hmargin 0 q h]
      exact hq (by rw [hζ,hn',sub_self])
  · intro i q hq hq'
    have hqE : q ∈ E := ⟨hq,hq'⟩
    fin_cases i
    · exact (min_le_left _ _).trans (h₀ q hqE)
    · exact (min_le_right _ _).trans (h₁ q hqE)

private theorem fixedScaleCorrection_smooth_bounded
    (f : Fin 2 → (ℝ × ℝ) → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) :
    (∀ i, ContDiff ℝ ∞ (shellInverseFourierInterpolation (f i))) ∧
      ∃ C > 0, ∀ i x y, ‖shellInverseFourierInterpolation (f i) (x-y)‖ ≤ C := by
  constructor
  · intro i
    obtain ⟨hi,hcompact⟩ := hf i
    have hmom (n : ℕ) : Integrable (fun q : ℝ × ℝ => ‖q‖ ^ n * ‖f i q‖) :=
      ((continuous_norm.pow n).mul hi.continuous.norm).integrable_of_hasCompactSupport
        (hcompact.norm.mul_left)
    have hFT : ContDiff ℝ ∞
        (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ (f i)) :=
      VectorFourier.contDiff_fourierIntegral (L := momentumPairingCLM) (fun n _ => hmom n)
    have hscale : ContDiff ℝ ∞
        (fun x : ℝ × ℝ => (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))) := by fun_prop
    rw [show shellInverseFourierInterpolation (f i) = fun x =>
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
          VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
            momentumPairingCLM.toLinearMap₁₂ (f i) (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) from
      funext (shellInverseFourierInterpolation_eq_scaledFourierIntegral (f i))]
    exact (hFT.comp hscale).const_smul _
  · let I (i : Fin 2) := ∫ q : ℝ × ℝ, ‖f i q‖
    let N := ((2 * Real.pi)^2 : ℝ)⁻¹
    have hN : 0 < N := by dsimp [N]; positivity
    have hI (i : Fin 2) : 0 ≤ I i := integral_nonneg (fun _ => norm_nonneg _)
    have hmax : 0 ≤ max (I 0) (I 1) := (hI 0).trans (le_max_left _ _)
    refine ⟨1 + N * max (I 0) (I 1),by positivity,?_⟩
    intro i x y
    have hb : I i ≤ max (I 0) (I 1) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul,
      Real.norm_eq_abs, abs_of_pos hN]
    apply (mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
      (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂ (f i) _) hN.le).trans
    exact (mul_le_mul_of_nonneg_left hb hN.le).trans (le_add_of_nonneg_left zero_le_one)

/-- A parallel (C.3) chart at the actual first-parameter cutoff with a
smooth fixed-scale covariance difference uniform over both endpoints
and both flavors. -/
theorem nativeFirstStepChart_with_covarianceCorrection
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖) :
    let D := firstParametersCutoff w d hd hangle
    ∃ A : AdaptedInfraredCutoffData,
      A.shell.D = kasteleynSymbol w ∧
      A.shell.p 0 = liquidRootPlus w ∧ A.shell.p 1 = liquidRootMinus w ∧
      (∀ (j : ℕ) (i : Fin 2) (q : ℝ × ℝ),
        nativeAdaptedInfraredShell A j q ≠ 0 → D.chi (A.shell.p i + q) = 1) ∧
      (∀ i, ContDiff ℝ ∞ (shellInverseFourierInterpolation (nativeFirstStepCorrectionSymbol d A i))) ∧
      ∃ C > 0, ∀ i x y,
        ‖shellInverseFourierInterpolation (nativeFirstStepCorrectionSymbol d A i) (x-y)‖ ≤ C := by
  intro D
  obtain ⟨A,hD,hp₀,hp₁,hmargin,hinside⟩ := nativeFirstStepChart_exists D
  refine ⟨A,hD,hp₀,hp₁,?_,fixedScaleCorrection_smooth_bounded _
    (nativeFirstStepCorrectionSymbol_regular w d hd hboundary hsep A hD hp₀ hp₁ hmargin)⟩
  intro j i q hq
  by_cases h : nativeAdaptedInfraredCutoff A j q = 0
  · apply hinside (j+1) i q
    intro h'
    exact hq (by simp only [nativeAdaptedInfraredShell,h,h',sub_self])
  · exact hinside j i q h

end TiltedIsing.Impl.RG.Weak51

