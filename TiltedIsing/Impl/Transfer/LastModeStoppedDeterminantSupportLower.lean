-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantScale
import Mathlib.Tactic

/-! # Quantitative lower bound inside the moving compensation support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped ContDiff Topology

private theorem stoppedDeterminant_compensatedTaylor
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    let P := F.physicalSetup z
    let p := physicalDispersionPlusCenter P
    ‖P.mu (p + q) - physicalDispersionJetPlus P q - physicalDispersionLinearPlusCLM P q‖ ≤
      dressedSourceBareCurvatureAmplitudeBound F.source * ‖q‖ ^ 2 := by
  intro P p
  let J := physicalDispersionJetPlusLinearCLM P
  have hj (u : ℝ × ℝ) : physicalDispersionJetPlus P u = P.mu p + J u := by
    have hcenter : physicalPlaneToComplex p = physicalDispersionPlusPoint P := by
      simp [p, physicalDispersionPlusCenter, physicalDispersionPoint, physicalPlaneToComplex]
    rw [P.mu_eq, hcenter, physicalDispersionPlusPoint, physicalChartPosition,
      (physicalParameterLocalInverseData P.D P.p0 P.hp0).rightInverse _ P.yInChart]
    simp [J, physicalDispersionJetPlus, physicalDispersionJetPlusLinearCLM_apply, add_assoc]
  have hsmooth : ContDiff ℝ ∞ P.mu := F.source.bareMomentumGevreyTwo.1
  have heq : physicalDressedDispersion P =ᶠ[𝓝 p]
      fun k => P.mu k - physicalDispersionJetPlus P (k - p) := by
    let r := min 1 (F.s₀.val / (4 * (dressedSourceChartControl F.source).matrixBound))
    have hr : 0 < r := lt_min one_pos (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
    have hcont : Continuous (fun k : ℝ × ℝ => momentumNorm (k - p)) := by
      unfold momentumNorm
      fun_prop
    have hn : ∀ᶠ k in 𝓝 p, momentumNorm (k - p) < r :=
      hcont.continuousAt (isOpen_Iio.mem_nhds (by simpa [momentumNorm] using hr))
    filter_upwards [hn] with k hk
    have h := F.toSmall.plus_localFormula z (k - p) hk
    change physicalDressedDispersion P (p + (k - p)) =
      P.mu (p + (k - p)) - physicalDispersionJetPlus P (k - p) at h
    rwa [show p + (k - p) = k by abel] at h
  have hj' : HasFDerivAt (fun k => physicalDispersionJetPlus P (k - p)) J p := by
    simp only [hj, map_sub]
    exact (J.hasFDerivAt.sub_const (J p)).const_add _
  have hder := (((hsmooth.differentiable (by simp) p).hasFDerivAt.sub hj').congr_of_eventuallyEq heq).unique
    (F.toSmall.plus_hasFDerivAt z)
  have hq := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L q) hder
  change fderiv ℝ P.mu p q - J q = physicalDispersionLinearPlusCLM P q at hq
  rw [← hq, hj, show P.mu (p + q) - (P.mu p + J q) - (fderiv ℝ P.mu p q - J q) =
    P.mu (p + q) - P.mu p - fderiv ℝ P.mu p q by abel]
  let A := dressedSourceBareGevreyAmplitude F.source
  let B := dressedSourceBareGevreyRadius F.source
  let H := dressedSourceBareCurvatureAmplitudeBound F.source
  have hA : 0 < A := dressedSourceBareGevreyAmplitude_pos _
  have hB : 0 < B := dressedSourceBareGevreyRadius_pos _
  have hH : 0 < H := dressedSourceBareCurvatureAmplitudeBound_pos _
  apply infrared_quadratic_taylor_bound hsmooth H hH.le
  intro k
  have h := dressedSourceBareGevrey_bound F.source 2 k
  change ‖iteratedFDeriv ℝ 2 P.mu k‖ ≤ A * B ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 at h
  refine h.trans ?_
  let Q := 2 * max (8 * (dressedSourceChartControl F.source).matrixBound) 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ₂ : 1 ≤ (Q + 1) ^ 2 := by nlinarith [sq_nonneg Q]
  change A * B ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 ≤
    (A * B ^ 2 * 4) * (Q + 1)^2 + (A * B ^ 2 * 4) * (Q + 1) + A + 1
  norm_num [Nat.factorial]
  nlinarith only [mul_le_mul_of_nonneg_left hQ₂ (show 0 ≤ A * B ^ 2 * 4 by positivity),
    show 0 ≤ (A * B ^ 2 * 4) * (Q + 1) by positivity, hA]

private theorem stoppedDeterminant_cutoffBounds
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    let P := F.physicalSetup z
    let M := (dressedSourceChartControl F.source).matrixBound
    0 ≤ physicalDispersionAdaptedCutoff P q ∧ physicalDispersionAdaptedCutoff P q ≤ 1 ∧
    (physicalDispersionAdaptedCutoff P q ≠ 0 → momentumNorm q ≤ M * F.s₀.1) ∧
    (physicalDispersionAdaptedCutoff P q ≠ 1 → F.s₀.1 ≤ 4 * M * momentumNorm q) := by
  intro P M
  let C := dressedSourceChartControl F.source
  let u : ℝ × ℝ := ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
    (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  change 0 ≤ P.chi u ∧ P.chi u ≤ 1 ∧ (P.chi u ≠ 0 → _) ∧ (P.chi u ≠ 1 → _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : 2 ≤ momentumNorm u
    · rw [P.chi_zero u h]
    · have hh := F.source.cutoffAntitone u (2, 0) (by simpa [momentumNorm] using le_of_lt (lt_of_not_ge h))
      change P.chi (2, 0) ≤ P.chi u at hh
      rwa [P.chi_zero (2, 0) (by norm_num [momentumNorm])] at hh
  · by_cases h : momentumNorm u ≤ 1
    · rw [P.chi_one u h]
    · have hh := F.source.cutoffAntitone (1, 0) u (by simpa [momentumNorm] using le_of_lt (lt_of_not_ge h))
      change P.chi u ≤ P.chi (1, 0) at hh
      rwa [P.chi_one (1, 0) (by norm_num [momentumNorm])] at hh
  · intro h
    have hcap := (dressedSourceFastScale_spec F.source).2.1.trans
      ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
        (dressedSourceContinuityEpsilon_spec F.source).2.1)
    apply C.plusSupport F.s₀.1 F.s₀.property (F.toFast.s₀_small.trans hcap)
      F.bStar F.bStar_pos (F.toFast.bStar_small.trans hcap) z.val z.property q
    have he := dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily z q
    change physicalDispersionAdaptedCutoff P q =
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ z.val q at he
    exact he ▸ h
  · intro h
    have hu : 1 < momentumNorm u := lt_of_not_ge (fun hu => h (P.chi_one u hu))
    have hnorm : momentumNorm u = momentumNorm (physicalDispersionCoordinateMap P q) / F.s₀.1 := by
      exact momentumNorm_div _ _ F.s₀.property
    have hq : F.s₀.1 < momentumNorm (physicalDispersionCoordinateMap P q) := by
      rw [hnorm, lt_div_iff₀ F.s₀.property, one_mul] at hu
      exact hu
    have hmap : (dressedSourceAdaptedCoordinateEquiv F.toSmall z) q =
        physicalDispersionCoordinateMap P q := by
      simp [P, dressedSourceAdaptedCoordinateEquiv, dressedSourceAdaptedCoordinateMap,
        physicalDispersionCoordinateMap, physicalDispersionLinearPlusCLM_apply,
        DressedDispersionSourceExactZeroFamily.physicalSetup,
        dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
        DressedDispersionSourceFamilySmall.toSourceFamily]
    have hbound := ((dressedSourceAdaptedCoordinateEquiv F.toSmall z).toContinuousLinearMap.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (F.toSmall.adaptedCoordinateEquiv_norm_le z) (norm_nonneg q))
    change ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall z) q‖ ≤ 2 * M * ‖q‖ at hbound
    rw [hmap] at hbound
    have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc
      _ ≤ momentumNorm (physicalDispersionCoordinateMap P q) := hq.le
      _ ≤ Real.sqrt 2 * ‖physicalDispersionCoordinateMap P q‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * (2 * M * ‖q‖) := mul_le_mul hsqrt hbound (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [show 2 * (2 * M * ‖q‖) = 4 * M * ‖q‖ by ring]
        exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) (mul_nonneg (by norm_num) C.matrixBound_pos.le)

/-- The exact-zero scale caps pay for the curvature and the transition jet
on the entire plus cutoff support (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem rgDressedDispersion_plusSupport_lower_of_scaleFloor
    (F : DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s) (hsF : s ≤ F.s₀.1)
    (z : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hcut : physicalDispersionAdaptedCutoff (F.physicalSetup z) q ≠ 0) :
    s * momentumNorm q ≤
      ‖physicalDressedDispersion (F.physicalSetup z) (physicalDispersionPlusCenter (F.physicalSetup z) + q)‖ := by
  let P := F.physicalSetup z
  let M := (dressedSourceChartControl F.source).matrixBound
  let c := (4 * M)⁻¹
  let H := dressedSourceBareCurvatureAmplitudeBound F.source
  have hM : 0 < M := (dressedSourceChartControl _).matrixBound_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hH : 0 < H := dressedSourceBareCurvatureAmplitudeBound_pos _
  have hG := (dressedSourcePointEstimate F.source).pointBound_pos
  have hcap := (le_div_iff₀ (by positivity : 0 < 8 * M * ((dressedSourcePointEstimate F.source).pointBound + 1))).mp
    (show F.s₀.1 ≤ 1 / (8 * M * ((dressedSourcePointEstimate F.source).pointBound + 1)) from by
      have hfast : F.s₀.1 ≤ dressedSourceFastScale F.source := F.toFast.s₀_small
      exact hfast.trans (by simpa only [one_div, M] using (dressedSourceFastScale_spec F.source).2.2.2.1))
  have hprod : 8 * M * F.s₀.1 ≤ 1 := by
    nlinarith only [hcap, mul_nonneg (mul_nonneg hM.le F.s₀.property.le) hG.le]
  have hs' : 2 * s ≤ c := by
    dsimp only [c]
    rw [inv_eq_one_div, le_div_iff₀ (mul_pos (by norm_num) hM)]
    nlinarith only [hprod, mul_le_mul_of_nonneg_left hsF (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) hM.le)]
  obtain ⟨hχlo, hχhi, hsup, htrans⟩ := stoppedDeterminant_cutoffBounds F z q
  have hcurv : H * M * F.s₀.1 ≤ c / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * H * M)).mp
      (F.s₀_small.trans (show dressedDispersionFamilyExactZeroScale F.source ≤ c / (4 * H * M) from
        (min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [h]
  have htransition : F.bStar * F.s₀.1 * (4 * M + 2) ≤ c / 4 := by
    let d := c / (4 * (4 * M + 2))
    have hcap' : dressedDispersionFamilyExactZeroScale F.source ≤ Real.sqrt d :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := mul_le_mul (F.bStar_small.trans hcap') (F.s₀_small.trans hcap')
      F.s₀.property.le (Real.sqrt_nonneg d)
    rw [← pow_two, Real.sq_sqrt (by dsimp [d]; positivity)] at h
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (4 * M + 2))).mp h
    nlinarith only [hh]
  have hqπ : momentumNorm q < Real.pi := by
    have hh := hsup hcut
    change momentumNorm q ≤ M * F.s₀.1 at hh
    linarith only [hh, hprod, Real.pi_gt_three]
  have hformula := F.toSmall.plus_supportedFormula z q hqπ hcut
  change physicalDressedDispersion P (physicalDispersionPlusCenter P + q) =
    P.mu (physicalDispersionPlusCenter P + q) -
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q at hformula
  have hTaylor := stoppedDeterminant_compensatedTaylor F z q
  have hqN := momentumNorm_nonneg q
  have hR : H * ‖q‖^2 ≤ c / 4 * momentumNorm q := by
    calc
      _ ≤ H * (momentumNorm q * momentumNorm q) := by
        rw [← pow_two]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (momentumProductNorm_le _) 2) hH.le
      _ ≤ _ := by
        rw [← mul_assoc]
        have hh : H * momentumNorm q ≤ H * M * F.s₀.1 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsup hcut) hH.le
        exact mul_le_mul_of_nonneg_right (hh.trans hcurv) hqN
  have hJet : ‖((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) *
      physicalDispersionJetPlus P q‖ ≤ c / 4 * momentumNorm q := by
    by_cases he : physicalDispersionAdaptedCutoff P q = 1
    · simpa [he] using (mul_nonneg (by positivity : 0 ≤ c / 4) hqN)
    let a := F.bStar * F.s₀.1
    have hcoord (v : ℂ) (hv : ‖v‖ ^ 2 ≤ ‖P.y.1‖ ^ 2 + ‖P.y.2.1‖ ^ 2 + ‖P.y.2.2‖ ^ 2) :
        ‖v‖ ≤ a :=
      ((Real.sqrt_sq (norm_nonneg v)).symm.le.trans (Real.sqrt_le_sqrt hv)).trans z.property
    have h0 := hcoord P.y.1 (by nlinarith [sq_nonneg ‖P.y.2.1‖, sq_nonneg ‖P.y.2.2‖])
    have h1 := hcoord P.y.2.1 (by nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.2‖])
    have h2 := hcoord P.y.2.2 (by nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.1‖])
    have hr := htrans (show physicalDispersionAdaptedCutoff P q ≠ 1 from he)
    have ha : 0 ≤ a := mul_nonneg F.bStar_pos.le F.s₀.property.le
    have hjet : ‖physicalDispersionJetPlus P q‖ ≤ a * (4 * M + 2) * momentumNorm q := by
      unfold physicalDispersionJetPlus
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg P.s0.property.le]
      calc
        _ ≤ (4 * M * momentumNorm q) * a + a * momentumNorm q + a * momentumNorm q :=
          add_le_add (add_le_add (mul_le_mul hr h0 (norm_nonneg _) (by positivity))
            (mul_le_mul h1 ((norm_fst_le q).trans (momentumProductNorm_le q)) (norm_nonneg _) ha))
            (mul_le_mul h2 ((norm_snd_le q).trans (momentumProductNorm_le q)) (norm_nonneg _) ha)
        _ = _ := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hχhi)]
    exact ((mul_le_mul_of_nonneg_right (sub_le_self _ hχlo) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (hjet.trans (mul_le_mul_of_nonneg_right htransition hqN))
  let L := physicalDispersionLinearPlusCLM P q
  let D := physicalDressedDispersion P (physicalDispersionPlusCenter P + q)
  have herror : ‖D - L‖ ≤ c / 2 * momentumNorm q := by
    change ‖physicalDressedDispersion P (physicalDispersionPlusCenter P + q) - L‖ ≤ _
    rw [hformula, show P.mu (physicalDispersionPlusCenter P + q) -
        (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q - L =
      (P.mu (physicalDispersionPlusCenter P + q) - physicalDispersionJetPlus P q - L) +
        ((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) * physicalDispersionJetPlus P q by push_cast; ring]
    exact ((norm_add_le _ _).trans (add_le_add (hTaylor.trans hR) hJet)).trans_eq (by ring)
  have hlinear : c * momentumNorm q ≤ ‖L‖ := by
    rw [show L = physicalDispersionLinearPlus P q from physicalDispersionLinearPlusCLM_apply _ _]
    exact dressedSourceAdaptedLinearLowerBound F.toSmall z q
  have ht : ‖L‖ ≤ ‖D‖ + ‖D - L‖ := by simpa only [sub_sub_cancel] using norm_sub_le D (D - L)
  change s * momentumNorm q ≤ ‖D‖
  linarith only [ht, herror, hlinear, mul_le_mul_of_nonneg_right hs' hqN]

end TiltedIsing.Impl.Transfer
