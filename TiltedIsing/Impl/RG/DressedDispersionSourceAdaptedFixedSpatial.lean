-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells

import Mathlib.Tactic

/-!
# Fixed spatial continuity for adapted dressed shells

The shell coefficients here use the adapted profiles `χ(A_y q/s_j)` required at §5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`]. The common support and denominator bounds are derived from the source chart family.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped Topology

/-- The moving adapted coordinate map has a uniform operator bound from the chart coefficient
entry bounds (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.adaptedCoordinateEquiv_norm_le
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    ‖(dressedSourceAdaptedCoordinateEquiv F y).toContinuousLinearMap‖ ≤
      2 * (dressedSourceChartControl F.source).matrixBound := by
  let C := dressedSourceChartControl F.source
  let M := dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hentries : ∀ i j, |M i j| ≤ C.matrixBound := by
    intro i j
    exact C.coordinateEntriesBound F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 i j
  have hmatrix := dressedChartMatrixApplyCLM_opNorm_le M C.matrixBound
    (le_of_lt C.matrixBound_pos) hentries
  have hmap : (dressedSourceAdaptedCoordinateEquiv F y).toContinuousLinearMap =
      dressedChartMatrixApplyCLM M := by
    apply ContinuousLinearMap.ext
    intro q
    change dressedSourceAdaptedCoordinateMap F y q =
      dressedChartMatrixApplyCLM M q
    rw [dressedChartMatrixApplyCLM_apply]
    simp [dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      physicalDispersionLinearPlus, physicalDispersionLinearCoefficient,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      dressedDispersionFamilyChartCoefficient, dressedDispersionFamilyChartPoint,
      M, dressedChartCoordinateMatrix, dressedDispersionFamilyCoordinateMatrix,
      dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
      Complex.mul_re, Complex.mul_im] <;> ring
  calc
    ‖(dressedSourceAdaptedCoordinateEquiv F y).toContinuousLinearMap‖ =
        ‖dressedChartMatrixApplyCLM M‖ := by rw [hmap]
    _ ≤ 2 * C.matrixBound := hmatrix

/-- The adapted cutoff profile is jointly continuous in the parameter and momentum. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellCutoff_jointContinuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) :
    Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      adaptedInfraredShellCutoff (F.adaptedShellData z.1) j z.2 := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)
  have hcoeffParent := dressedDispersionSourceFamily_linearCoefficient_continuous
    F.toSourceFamily
  have hparam : Continuous F.sourceParameter := by
    apply continuous_induced_rng.mpr
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar => y.1
    exact continuous_subtype_val
  have hcoeff : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionLinearCoefficient (P y) := hcoeffParent.comp hparam
  have hcoeffPair : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionLinearCoefficient (P z.1) := hcoeff.comp continuous_fst
  have hfirst := continuous_fst.comp hcoeffPair
  have hsecond := continuous_snd.comp hcoeffPair
  have hqFirst : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      (z.2.1 : ℂ) := Complex.ofRealCLM.continuous.comp
        (continuous_fst.comp continuous_snd)
  have hqSecond : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      (z.2.2 : ℂ) := Complex.ofRealCLM.continuous.comp
        (continuous_snd.comp continuous_snd)
  have hlinear : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionLinearPlus (P z.1) z.2 := by
    unfold physicalDispersionLinearPlus
    exact (hfirst.mul hqFirst).add (hsecond.mul hqSecond)
  have hcoord : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionCoordinateMap (P z.1) z.2 := by
    unfold physicalDispersionCoordinateMap
    exact (Complex.continuous_re.comp hlinear).prodMk
      (Complex.continuous_im.comp hlinear)
  have hscaled (n : ℕ) :
      Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
        ((physicalDispersionCoordinateMap (P z.1) z.2).1 /
            infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n),
          (physicalDispersionCoordinateMap (P z.1) z.2).2 /
            infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n)) := by
    exact ((continuous_fst.comp hcoord).div_const
        (infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n))).prodMk
      ((continuous_snd.comp hcoord).div_const
        (infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n)))
  have hchi : Continuous F.source.chart.chi := F.source.cutoffGevreyTwo.1.continuous
  have hcut (n : ℕ) :
      Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
        F.source.chart.chi
          ((physicalDispersionCoordinateMap (P z.1) z.2).1 /
              infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n),
            (physicalDispersionCoordinateMap (P z.1) z.2).2 /
              infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n)) :=
    hchi.comp (hscaled n)
  have hscale (k : ℕ) (y : DressedSourceParameter F.s₀.1 F.bStar) :
      infraredScale (F.adaptedShellData y).shell k =
        infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) k := by
    simp [infraredScale, DressedDispersionSourceFamilySmall.adaptedShellData,
      DressedDispersionSourceFamilySmall.adaptedShellBase]
  have hA (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
      (F.adaptedShellData y).A q = physicalDispersionCoordinateMap (P y) q := by
    simp [DressedDispersionSourceFamilySmall.adaptedShellData,
      dressedSourceAdaptedCoordinateEquiv, dressedSourceAdaptedCoordinateMap,
      physicalDispersionCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      P, DressedDispersionSourceFamilySmall.sourceParameter,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily]
  have hformula (n : ℕ) (z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ)) :
      adaptedInfraredCutoff (F.adaptedShellData z.1) (j + n) z.2 =
        F.source.chart.chi
          ((physicalDispersionCoordinateMap (P z.1) z.2).1 /
              infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n),
            (physicalDispersionCoordinateMap (P z.1) z.2).2 /
              infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n)) := by
    rw [adaptedInfraredCutoff, hscale (j + n) z.1]
    let s := infraredScale (F.adaptedShellBase (dressedSourceZeroParameter F)) (j + n)
    have hs : 0 < s := by
      dsimp [s, infraredScale]
      exact div_pos (F.adaptedShellBase (dressedSourceZeroParameter F)).dStar.property
        (by positivity)
    have hsmul : (F.adaptedShellData z.1).A (s⁻¹ • z.2) =
        s⁻¹ • (F.adaptedShellData z.1).A z.2 := by simp
    rw [hsmul, hA z.1 z.2]
    exact congrArg F.source.chart.chi (by
      ext <;> simp [s, smul_eq_mul, div_eq_mul_inv] <;> ring)
  change Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
    adaptedInfraredCutoff (F.adaptedShellData z.1) j z.2 -
      adaptedInfraredCutoff (F.adaptedShellData z.1) (j + 1) z.2
  have hcut0 : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      adaptedInfraredCutoff (F.adaptedShellData z.1) j z.2 :=
    (hcut 0).congr (fun z => (hformula 0 z).symm)
  have hcut1 : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      adaptedInfraredCutoff (F.adaptedShellData z.1) (j + 1) z.2 :=
    (hcut 1).congr (fun z => (hformula 1 z).symm)
  exact hcut0.sub hcut1

/-- Every nonzero adapted shell profile lies in a common small ball, uniformly in the source
parameter and shell index. The chart margin is the post-change-of-coordinates scale required (§5.4.1 [`sec:infrared-scales`]). -/
theorem DressedDispersionSourceFamilySmall.adaptedShellCutoff_support_small
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (q : ℝ × ℝ)
    (hcut : adaptedInfraredShellCutoff (F.adaptedShellData y) j q ≠ 0) :
    ‖q‖ ≤ F.sourceShellFamilyData.localRadius / 64 := by
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by
    dsimp [s, infraredScale, D]
    exact div_pos F.adaptedShellScale.property (by positivity)
  have hcancel : s • (s⁻¹ • q) = q := by
    ext <;> simp [smul_smul, ne_of_gt hs]
  have hrescaled : adaptedRescaledShellCutoff D j (s⁻¹ • q) ≠ 0 := by
    have h := adaptedInfraredShellCutoff_rescale D j (s⁻¹ • q)
    rw [hcancel] at h
    rw [← h]
    exact hcut
  have hwindow := adaptedRescaledShellCutoff_window D j (s⁻¹ • q) hrescaled
  have hAmap : D.A (s⁻¹ • q) = s⁻¹ • D.A q := D.A.map_smul _ _
  have hscaleNorm : momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q) :=
    momentumNorm_scale (D.A q) s⁻¹ (by positivity)
  have hupper : momentumNorm (D.A q) ≤ 2 * s := by
    rw [hAmap, hscaleNorm] at hwindow
    have hmul := mul_le_mul_of_nonneg_left hwindow.2 hs.le
    have hcancel' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      momentumNorm (D.A q) = s * (s⁻¹ * momentumNorm (D.A q)) := by
        rw [← mul_assoc, hcancel', one_mul]
      _ ≤ s * 2 := hmul
      _ = 2 * s := by ring
  have hqA : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr
        exact momentumProductNorm_le _
  have hmargin := F.adaptedShellScale_chart_margin y
  have hstar : D.shell.dStar.1 = F.adaptedShellScale.1 := rfl
  have hmargin' : 2 * (F.adaptedShellScale.1 *
        ‖D.A.symm.toContinuousLinearMap‖) ≤
      (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
    simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using hmargin
  have hscaleSmall : (uniformInfraredShellScale F.sourceShellFamilyData).1 ≤
      F.sourceShellFamilyData.localRadius / 16 := by
    dsimp [uniformInfraredShellScale]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (min_le_right 1 F.sourceShellFamilyData.localRadius) (by norm_num))
  have hradius : 0 < F.sourceShellFamilyData.localRadius :=
    F.sourceShellFamilyData.localRadius_pos
  calc
    ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) := by
      exact hqA.trans (mul_le_mul_of_nonneg_left hupper (norm_nonneg _))
    _ ≤ 2 * F.adaptedShellScale.1 *
        ‖D.A.symm.toContinuousLinearMap‖ := by
      have hsle : s ≤ F.adaptedShellScale.1 := by
        rw [← hstar]
        exact infraredScale_le_dStar D.shell j
      calc
        ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) ≤
            ‖D.A.symm.toContinuousLinearMap‖ * (2 * F.adaptedShellScale.1) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        _ = 2 * F.adaptedShellScale.1 *
            ‖D.A.symm.toContinuousLinearMap‖ := by ring
    _ ≤ (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
      nlinarith [hmargin']
    _ ≤ F.sourceShellFamilyData.localRadius / 64 := by
      nlinarith [hscaleSmall]

/-- The local dressed denominator is continuous for displacements in the physical chart. The
plus identity is the source's local formula; the minus identity follows from conjugation
(eq. (5.21) [`eq:physical-dispersion`]). -/
theorem DressedDispersionSourceFamilySmall.adaptedLocalDispersion_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (flavor : Fin 2) (q : ℝ × ℝ)
    (hsmall : momentumNorm q < min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      localDispersion (F.sourceShellData y) flavor q := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F.toSourceFamily y
  have hp := dressedDispersionSourceFamily_plusPoint_continuous F.toSourceFamily
  have hcenter : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionPlusCenter (P y) := by
    change Continuous fun y => Complex.equivRealProd (physicalDispersionPlusPoint (P y))
    exact Complex.lipschitz_equivRealProd.continuous.comp hp
  have hplane : Continuous physicalPlaneToComplex := by
    unfold physicalPlaneToComplex
    fun_prop
  have hplusCont (z : ℝ × ℝ) :
      Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (P y).mu (physicalDispersionPlusCenter (P y) + z) -
          physicalDispersionJetPlus (P y) z := by
    have hmomentum : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        physicalPlaneToComplex (physicalDispersionPlusCenter (P y) + z) :=
      hplane.comp (hcenter.add continuous_const)
    have hmu : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        F.source.chart.D.μ
          (physicalPlaneToComplex (physicalDispersionPlusCenter (P y) + z)) :=
      F.source.chart.D.smooth.continuous.comp hmomentum
    have hjet : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        physicalDispersionJetPlus (P y) z := by
      change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (F.s₀.1 : ℂ) * y.1.1 + y.1.2.1 * (z.1 : ℂ) + y.1.2.2 * (z.2 : ℂ)
      fun_prop
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      F.source.chart.D.μ
        (physicalPlaneToComplex (physicalDispersionPlusCenter (P y) + z)) -
          physicalDispersionJetPlus (P y) z
    exact hmu.sub hjet
  have hplusEq (y : DressedSourceParameter F.s₀.1 F.bStar) :
      localDispersion (F.sourceShellData y) 0 q =
        (P y).mu (physicalDispersionPlusCenter (P y) + q) -
          physicalDispersionJetPlus (P y) q := by
    calc
      localDispersion (F.sourceShellData y) 0 q =
          physicalDressedDispersion (P y) (physicalDispersionPlusCenter (P y) + q) := by
            simp [localDispersion, F.sourceShellData_D_eq, F.sourceShellData_p_eq,
              physicalDispersionPlusCenter, physicalDispersionPoint, P]
      _ = (P y).mu (physicalDispersionPlusCenter (P y) + q) -
          physicalDispersionJetPlus (P y) q := by
            simpa [P] using F.plus_localFormula y q hsmall
  have hminusEq (y : DressedSourceParameter F.s₀.1 F.bStar) :
      localDispersion (F.sourceShellData y) 1 q =
        star ((P y).mu (physicalDispersionPlusCenter (P y) + (-q.1, -q.2)) -
          physicalDispersionJetPlus (P y) (-q.1, -q.2)) := by
    let Py := P y
    have hconj := dressedDispersionSourceFamily_dressedConjugation F.toSourceFamily y
      (physicalDispersionPlusCenter Py + (-q.1, -q.2))
    have hcenters : physicalDispersionMinusCenter Py = -physicalDispersionPlusCenter Py := by
      ext <;> simp [physicalDispersionMinusCenter, physicalDispersionPlusCenter,
        physicalDispersionPoint, physicalDispersionPlusPoint, Py] <;> ring
    have hlocal : localDispersion (F.sourceShellData y) 1 q =
        physicalDressedDispersion Py (physicalDispersionMinusCenter Py + q) := by
      simp [localDispersion, F.sourceShellData_D_eq, F.sourceShellData_p_eq,
        physicalDispersionMinusCenter, physicalDispersionPoint, Py, P]
    have harg : -(physicalDispersionPlusCenter Py + (-q.1, -q.2)) =
        physicalDispersionMinusCenter Py + q := by
      rw [hcenters]
      ext <;> simp <;> ring
    rw [hlocal, ← harg, hconj]
    have hformula := F.plus_localFormula y (-q.1, -q.2)
      (by simpa [momentumNorm] using hsmall)
    simpa [Py, P] using congrArg star hformula
  fin_cases flavor
  · exact (hplusCont q).congr fun y => (hplusEq y).symm
  · exact (continuous_star.comp (hplusCont (-q.1, -q.2))).congr fun y =>
      (hminusEq y).symm

/-- The local radius of a fixed adapted shell support is within the chart where the moving
denominator has its source formula. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellCutoff_support_small_momentum
    (F : DressedDispersionSourceFamilySmall)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ F.sourceShellFamilyData.localRadius / 64) :
    momentumNorm q < min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  have hnorm := momentumNorm_le_sqrt_two_mul_productNorm q
  have hradius := F.sourceShellFamilyData_localRadius_le_chartRadius
  calc
    momentumNorm q ≤ Real.sqrt 2 * ‖q‖ := hnorm
    _ ≤ Real.sqrt 2 * (F.sourceShellFamilyData.localRadius / 64) :=
      mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)
    _ < F.sourceShellFamilyData.localRadius := by
      nlinarith [F.sourceShellFamilyData.localRadius_pos, hsqrt]
    _ ≤ min 1 (F.s₀.1 /
        (4 * (dressedSourceChartControl F.source).matrixBound)) := hradius

/-- Every radial cutoff value lies between zero and one. -/
private theorem adaptedShellChi_mem_unit (D : InfraredShellData) (q : ℝ × ℝ) :
    0 ≤ D.chi q ∧ D.chi q ≤ 1 := by
  have hone : D.chi (0, 0) = 1 := D.chi_one _ (by simp [momentumNorm])
  have hnorm : momentumNorm (0, 0) ≤ momentumNorm q := by
    rw [show momentumNorm (0, 0) = 0 by simp [momentumNorm]]
    exact momentumNorm_nonneg q
  have hupper : D.chi q ≤ 1 := by
    calc
      D.chi q ≤ D.chi (0, 0) := D.chi_antitone (0, 0) q hnorm
      _ = 1 := hone
  by_cases hq : 2 ≤ momentumNorm q
  · rw [D.chi_zero q hq]
    exact ⟨by norm_num, by norm_num⟩
  · have hq' : momentumNorm q ≤ 2 := le_of_not_ge hq
    have hzero : D.chi (2, 0) = 0 := D.chi_zero _ (by simp [momentumNorm])
    have hlower : D.chi (2, 0) ≤ D.chi q := D.chi_antitone q (2, 0) (by
      simpa [momentumNorm] using hq')
    rw [hzero] at hlower
    exact ⟨hlower, hupper⟩

/-- The adapted shell numerator is bounded in absolute value by one. -/
theorem adaptedInfraredShellCutoff_abs_le_one
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    |adaptedInfraredShellCutoff D j q| ≤ 1 := by
  unfold adaptedInfraredShellCutoff adaptedInfraredCutoff
  have h₁ := adaptedShellChi_mem_unit D.shell
    (D.A ((infraredScale D.shell j)⁻¹ • q))
  have h₂ := adaptedShellChi_mem_unit D.shell
    (D.A ((infraredScale D.shell (j + 1))⁻¹ • q))
  rcases h₁ with ⟨h₁₀, h₁₁⟩
  rcases h₂ with ⟨h₂₀, h₂₁⟩
  rw [abs_le]
  constructor <;> nlinarith

/-- The common shell scale is unchanged by the adapted coordinate map, independent of `y`. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellScale_parameter_eq
    (F : DressedDispersionSourceFamilySmall)
    (y z : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) :
    infraredScale (F.adaptedShellData y).shell j =
      infraredScale (F.adaptedShellData z).shell j := by
  simp [infraredScale, DressedDispersionSourceFamilySmall.adaptedShellData,
    DressedDispersionSourceFamilySmall.adaptedShellBase]

/-- The adapted shell multiplier is continuous in the moving parameter. Near the chart origin
the shell numerator vanishes, while outside the common adapted support ball it vanishes for all
parameters; on the remaining annulus both denominator and numerator are continuous. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellMultiplier_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q := by
  by_cases hqzero : q = (0, 0)
  · subst q
    have hzero (y : DressedSourceParameter F.s₀.1 F.bStar) :
        adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor (0, 0) = 0 := by
      have hcut : adaptedInfraredShellCutoff (F.adaptedShellData y) j (0, 0) = 0 := by
        simp [adaptedInfraredShellCutoff, adaptedInfraredCutoff]
      simp [adaptedInfraredShellMultiplier, hcut]
    exact continuous_const.congr fun y => (hzero y).symm
  by_cases hsmallBall : ‖q‖ ≤ F.sourceShellFamilyData.localRadius / 64
  · have hsmall := F.adaptedShellCutoff_support_small_momentum q hsmallBall
    have hball : q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceShellFamilyData.localRadius := by
      have hlt : ‖q‖ < F.sourceShellFamilyData.localRadius := by
        nlinarith [F.sourceShellFamilyData.localRadius_pos, hsmallBall]
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hden (y : DressedSourceParameter F.s₀.1 F.bStar) :
        localDispersion (F.adaptedShellData y).shell flavor q ≠ 0 := by
      have hlocal := F.sourceShellFamilyData.localLowerBound y flavor q hball
      have hlocalDen : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
          ‖localDispersion (F.adaptedShellData y).shell flavor q‖ := by
        simpa [localDispersion, DressedDispersionSourceFamilySmall.adaptedShellData,
          DressedDispersionSourceFamilySmall.adaptedShellBase,
          DressedDispersionSourceFamilySmall.sourceShellData,
          uniformInfraredShellFamilyData.shell,
          F.sourceShellFamilyData_dispersion y] using hlocal.1
      have hqprod : 0 < ‖q‖ := norm_pos_iff.mpr hqzero
      have hqnorm : 0 < momentumNorm q := lt_of_lt_of_le hqprod
        (momentumProductNorm_le q)
      have hpos : 0 < ‖localDispersion (F.adaptedShellData y).shell flavor q‖ :=
        (mul_pos F.sourceShellFamilyData.localConstant_pos hqnorm).trans_le hlocalDen
      exact norm_pos_iff.mp hpos
    have hdencont := F.adaptedLocalDispersion_parameterContinuous flavor q hsmall
    have hrecip : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (localDispersion (F.adaptedShellData y).shell flavor q)⁻¹ := hdencont.inv₀ hden
    have hjoint := F.adaptedShellCutoff_jointContinuous j
    have hparameter : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar => (y, q) :=
      continuous_id.prodMk continuous_const
    have hnumReal : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        adaptedInfraredShellCutoff (F.adaptedShellData y) j q := by
      have h := hjoint.comp hparameter
      exact h.congr fun y => rfl
    have hnum : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (adaptedInfraredShellCutoff (F.adaptedShellData y) j q : ℂ) :=
      Complex.ofRealCLM.continuous.comp hnumReal
    have hmul : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (adaptedInfraredShellCutoff (F.adaptedShellData y) j q : ℂ) *
          (localDispersion (F.adaptedShellData y).shell flavor q)⁻¹ := hnum.mul hrecip
    apply hmul.congr
    intro y
    simp [adaptedInfraredShellMultiplier, hden y, div_eq_mul_inv]
  · have hlarge : F.sourceShellFamilyData.localRadius / 64 < ‖q‖ := lt_of_not_ge hsmallBall
    have hcutzero (y : DressedSourceParameter F.s₀.1 F.bStar) :
        adaptedInfraredShellCutoff (F.adaptedShellData y) j q = 0 := by
      by_contra hcut
      have hsupport := F.adaptedShellCutoff_support_small y j q hcut
      linarith
    have hzero (y : DressedSourceParameter F.s₀.1 F.bStar) :
        adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q = 0 := by
      simp [adaptedInfraredShellMultiplier, hcutzero y]
    exact continuous_const.congr fun y => (hzero y).symm

/-- A nonzero adapted shell numerator lies in its elliptic annulus in the unscaled momentum
coordinates. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellCutoff_window
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (q : ℝ × ℝ)
    (hcut : adaptedInfraredShellCutoff (F.adaptedShellData y) j q ≠ 0) :
    infraredScale (F.adaptedShellData y).shell j / 2 ≤
        momentumNorm ((F.adaptedShellData y).A q) ∧
      momentumNorm ((F.adaptedShellData y).A q) ≤
        2 * infraredScale (F.adaptedShellData y).shell j := by
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hcancel : s • (s⁻¹ • q) = q := by
    ext <;> simp [smul_smul, ne_of_gt hs]
  have hrescaled : adaptedRescaledShellCutoff D j (s⁻¹ • q) ≠ 0 := by
    have h := adaptedInfraredShellCutoff_rescale D j (s⁻¹ • q)
    rw [hcancel] at h
    rw [← h]
    exact hcut
  have hw := adaptedRescaledShellCutoff_window D j (s⁻¹ • q) hrescaled
  have hA : D.A (s⁻¹ • q) = s⁻¹ • D.A q := D.A.map_smul _ _
  have hscale : momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q) :=
    momentumNorm_scale (D.A q) s⁻¹ (by positivity)
  rw [hA, hscale] at hw
  have hcancel' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  constructor
  · calc
      s / 2 = s * (1 / 2) := by ring
      _ ≤ s * (s⁻¹ * momentumNorm (D.A q)) :=
        mul_le_mul_of_nonneg_left hw.1 hs.le
      _ = momentumNorm (D.A q) := by rw [← mul_assoc, hcancel', one_mul]
  · calc
      momentumNorm (D.A q) = s * (s⁻¹ * momentumNorm (D.A q)) := by
        rw [← mul_assoc, hcancel', one_mul]
      _ ≤ s * 2 := mul_le_mul_of_nonneg_left hw.2 hs.le
      _ = 2 * s := by ring

/-- A compactly supported majorant for each fixed adapted shell multiplier. -/
@[expose] noncomputable def dressedSourceAdaptedShellEnvelope
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  ((4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound) /
      (F.sourceShellFamilyData.localConstant *
        infraredScale (F.adaptedShellData (dressedSourceZeroParameter F)).shell j)) *
    (Metric.closedBall (0 : ℝ × ℝ)
      (F.sourceShellFamilyData.localRadius / 64)).indicator (fun _ => 1) q

theorem DressedDispersionSourceFamilySmall.dressedSourceAdaptedShellEnvelope_nonneg
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (q : ℝ × ℝ) :
    0 ≤ dressedSourceAdaptedShellEnvelope F j q := by
  unfold dressedSourceAdaptedShellEnvelope
  have hc : 0 < F.sourceShellFamilyData.localConstant :=
    F.sourceShellFamilyData.localConstant_pos
  have hs : 0 < infraredScale
      (F.adaptedShellData (dressedSourceZeroParameter F)).shell j := by
    dsimp [infraredScale]
    exact div_pos
      (F.adaptedShellData (dressedSourceZeroParameter F)).shell.dStar.property
      (by positivity)
  have hM : 0 < (dressedSourceChartControl F.source).matrixBound :=
    (dressedSourceChartControl F.source).matrixBound_pos
  have hcoef : 0 ≤ (4 * Real.sqrt 2 *
      (dressedSourceChartControl F.source).matrixBound) /
      (F.sourceShellFamilyData.localConstant *
        infraredScale (F.adaptedShellData (dressedSourceZeroParameter F)).shell j) :=
    div_nonneg (by positivity) (mul_nonneg hc.le hs.le)
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ)
      (F.sourceShellFamilyData.localRadius / 64)
  · simp [dressedSourceAdaptedShellEnvelope, hq]
    exact hcoef
  · simp [dressedSourceAdaptedShellEnvelope, hq]

/-- The adapted shell multiplier is bounded by a common integrable envelope, using the local
linear lower bound and uniform chart coefficient control. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellMultiplier_le_envelope
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) :
    ‖adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q‖ ≤
      dressedSourceAdaptedShellEnvelope F j q := by
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  let s₀ := infraredScale
    (F.adaptedShellData (dressedSourceZeroParameter F)).shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hscaleEq : s = s₀ := F.adaptedShellScale_parameter_eq y
    (dressedSourceZeroParameter F) j
  by_cases hcut : adaptedInfraredShellCutoff D j q = 0
  · rw [show adaptedInfraredShellMultiplier D j flavor q = 0 by
      simp [adaptedInfraredShellMultiplier, hcut]]
    simpa using F.dressedSourceAdaptedShellEnvelope_nonneg j q
  · have hballsmall := F.adaptedShellCutoff_support_small y j q hcut
    have hclosed : q ∈ Metric.closedBall (0 : ℝ × ℝ)
        (F.sourceShellFamilyData.localRadius / 64) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hballsmall
    have hball : q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceShellFamilyData.localRadius := by
      have hlt : ‖q‖ < F.sourceShellFamilyData.localRadius := by
        nlinarith [F.sourceShellFamilyData.localRadius_pos, hballsmall]
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hwindow := F.adaptedShellCutoff_window y j q hcut
    have hlocal := F.sourceShellFamilyData.localLowerBound y flavor q hball
    have hDdata : D.shell.toShellDispersionData =
        F.sourceShellFamilyData.dispersion y := by
      change (F.adaptedShellBase y).toShellDispersionData = _
      exact F.adaptedShellBase_dispersion_eq y
    have hlinear : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
        momentumNorm (D.A q) := by
      have hlin := hlocal.2
      have hlinD :
          ‖linearDispersion D.shell flavor q‖ = momentumNorm (D.A q) := by
        fin_cases flavor
        · exact D.linear_plus_norm q
        · change ‖linearDispersion D.shell (1 : Fin 2) q‖ = momentumNorm (D.A q)
          rw [D.linear_minus_reflection q, norm_neg, norm_star, D.linear_plus_norm q]
      have hlin' : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
          ‖linearDispersion D.shell flavor q‖ := by
        have hlinD' := hlin
        rw [← hDdata] at hlinD'
        change F.sourceShellFamilyData.localConstant * momentumNorm q ≤
          ‖D.shell.differential flavor q‖ at hlinD'
        simpa [linearDispersion] using hlinD'
      rw [hlinD] at hlin'
      exact hlin'
    have hAop : ‖D.A.toContinuousLinearMap‖ ≤
        2 * (dressedSourceChartControl F.source).matrixBound := by
      change ‖(dressedSourceAdaptedCoordinateEquiv F y).toContinuousLinearMap‖ ≤ _
      exact F.adaptedCoordinateEquiv_norm_le y
    have hK : 0 < (dressedSourceChartControl F.source).matrixBound :=
      (dressedSourceChartControl F.source).matrixBound_pos
    have hMpos : 0 < 4 * Real.sqrt 2 *
        (dressedSourceChartControl F.source).matrixBound :=
      mul_pos (by positivity) hK
    have hAupper : momentumNorm (D.A q) ≤
        2 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound *
          momentumNorm q := by
      calc
        momentumNorm (D.A q) ≤ Real.sqrt 2 * ‖D.A q‖ :=
          momentumNorm_le_sqrt_two_mul_productNorm _
        _ ≤ Real.sqrt 2 * (‖D.A.toContinuousLinearMap‖ * ‖q‖) := by
          gcongr
          exact D.A.toContinuousLinearMap.le_opNorm q
        _ ≤ Real.sqrt 2 *
            (2 * (dressedSourceChartControl F.source).matrixBound * momentumNorm q) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul hAop (momentumProductNorm_le q)
            (norm_nonneg q) (mul_nonneg (by norm_num) hK.le)
        _ = _ := by ring
    have hqLower :
        s / (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound) ≤
          momentumNorm q := by
      apply (div_le_iff₀ hMpos).2
      have hwindowLower : s / 2 ≤ momentumNorm (D.A q) := by
        simpa [D, s] using hwindow.1
      nlinarith [hwindowLower, hAupper]
    have hdenLower : F.sourceShellFamilyData.localConstant *
        (s / (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound)) ≤
          ‖localDispersion D.shell flavor q‖ := by
      have hnonlinear : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
          ‖localDispersion D.shell flavor q‖ := by
        have hlocalD' := hlocal.1
        rw [← hDdata] at hlocalD'
        simpa [localDispersion] using hlocalD'
      exact (mul_le_mul_of_nonneg_left hqLower
        F.sourceShellFamilyData.localConstant_pos.le).trans hnonlinear
    have hdenpos : 0 < ‖localDispersion D.shell flavor q‖ := by
      have hc := F.sourceShellFamilyData.localConstant_pos
      have hM := (dressedSourceChartControl F.source).matrixBound_pos
      have hs' : 0 < s := hs
      have hleft : 0 < F.sourceShellFamilyData.localConstant *
          (s / (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound)) :=
        mul_pos hc (div_pos hs' (by positivity))
      exact hleft.trans_le hdenLower
    have hden : localDispersion D.shell flavor q ≠ 0 := norm_pos_iff.mp hdenpos
    have hnum := adaptedInfraredShellCutoff_abs_le_one D j q
    have hratio : ‖adaptedInfraredShellMultiplier D j flavor q‖ ≤
        (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound) /
          (F.sourceShellFamilyData.localConstant * s) := by
      rw [adaptedInfraredShellMultiplier, dif_pos hden, norm_div, Complex.norm_real]
      calc
        |adaptedInfraredShellCutoff D j q| / ‖localDispersion D.shell flavor q‖ ≤
            1 / ‖localDispersion D.shell flavor q‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ 1 / (F.sourceShellFamilyData.localConstant *
            (s / (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound))) :=
          one_div_le_one_div_of_le (by
            exact mul_pos F.sourceShellFamilyData.localConstant_pos
              (div_pos hs hMpos)) hdenLower
        _ = (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound) /
            (F.sourceShellFamilyData.localConstant * s) := by
          field_simp [ne_of_gt F.sourceShellFamilyData.localConstant_pos,
            ne_of_gt hs, ne_of_gt hMpos] <;> ring
    rw [dressedSourceAdaptedShellEnvelope, Set.indicator_of_mem hclosed]
    change ‖adaptedInfraredShellMultiplier D j flavor q‖ ≤ _
    simpa [s₀, hscaleEq] using hratio

/-- The common adapted shell envelope is integrable because it is supported in a compact ball. -/
theorem DressedDispersionSourceFamilySmall.dressedSourceAdaptedShellEnvelope_integrable
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) :
    Integrable (dressedSourceAdaptedShellEnvelope F j) (volume.prod volume) := by
  let R := F.sourceShellFamilyData.localRadius / 64
  let s := infraredScale
    (F.adaptedShellData (dressedSourceZeroParameter F)).shell j
  let C := (4 * Real.sqrt 2 * (dressedSourceChartControl F.source).matrixBound) /
    (F.sourceShellFamilyData.localConstant * s)
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos F.sourceShellFamilyData.localRadius_pos (by norm_num)
  have hs : 0 < s := by
    dsimp [s, infraredScale]
    exact div_pos
      (F.adaptedShellData (dressedSourceZeroParameter F)).shell.dStar.property
      (by positivity)
  have hM : 0 < (dressedSourceChartControl F.source).matrixBound :=
    (dressedSourceChartControl F.source).matrixBound_pos
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by positivity)
      (mul_nonneg F.sourceShellFamilyData.localConstant_pos.le hs.le)
  have hfinite : volume (Metric.closedBall (0 : ℝ × ℝ) R) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  have hOn : IntegrableOn (fun _ : ℝ × ℝ => C)
      (Metric.closedBall (0 : ℝ × ℝ) R) (volume.prod volume) := integrableOn_const hfinite.ne
  have hIndicator := hOn.integrable_indicator measurableSet_closedBall
  have heq : dressedSourceAdaptedShellEnvelope F j =
      (Metric.closedBall (0 : ℝ × ℝ) R).indicator (fun _ => C) := by
    funext q
    by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · simp [dressedSourceAdaptedShellEnvelope, R, C, s, hq]
    · simp [dressedSourceAdaptedShellEnvelope, R, C, s, hq]
  rw [heq]
  exact hIndicator

/-- The normalized fixed-spatial coefficient of an adapted dressed infrared shell. -/
noncomputable def dressedSourceAdaptedShellCoefficientIntegrand
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q *
    physicalMomentumCharacter x q

/-- Fixed-spatial coefficient for the adapted shell covariance. -/
noncomputable def dressedSourceAdaptedShellSpatialCoefficient
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    ∫ q : ℝ × ℝ, dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q
      ∂(volume.prod volume)

private theorem dressedSourceCharacter_continuous (x : ℤ × ℤ) :
    Continuous (physicalMomentumCharacter x) := by
  unfold physicalMomentumCharacter
  fun_prop

private theorem dressedSourceCharacter_norm (x : ℤ × ℤ) (q : ℝ × ℝ) :
    ‖physicalMomentumCharacter x q‖ = 1 := by
  unfold physicalMomentumCharacter
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Every fixed-spatial coefficient of the adapted shell covariance is continuous in the moving
source parameter, by dominated convergence with the common chart envelope. -/
theorem DressedDispersionSourceFamilySmall.dressedSourceAdaptedShellSpatialCoefficient_continuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2)
    (x : ℤ × ℤ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedSourceAdaptedShellSpatialCoefficient F y j flavor x := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hDCT : Filter.Tendsto
      (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        ∫ q : ℝ × ℝ, dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q
          ∂(volume.prod volume))
      (𝓝 y₀)
      (𝓝 (∫ q : ℝ × ℝ,
        dressedSourceAdaptedShellCoefficientIntegrand F y₀ j flavor x q
          ∂(volume.prod volume))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := dressedSourceAdaptedShellEnvelope F j) (μ := volume.prod volume)
    · filter_upwards with y
      have hmeas : Measurable fun q : ℝ × ℝ =>
          dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q := by
        unfold dressedSourceAdaptedShellCoefficientIntegrand
        exact ((adaptedInfraredShellMultiplier_contDiff
          (F.adaptedShellData y) j flavor).continuous.mul
          (dressedSourceCharacter_continuous x)).measurable
      exact hmeas.aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with q
      calc
        ‖dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q‖ =
            ‖adaptedInfraredShellMultiplier (F.adaptedShellData y) j flavor q‖ := by
              simp [dressedSourceAdaptedShellCoefficientIntegrand, dressedSourceCharacter_norm]
        _ ≤ dressedSourceAdaptedShellEnvelope F j q :=
          F.adaptedShellMultiplier_le_envelope y j flavor q
    · exact F.dressedSourceAdaptedShellEnvelope_integrable j
    · filter_upwards with q
      have hcont : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
          dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q := by
        unfold dressedSourceAdaptedShellCoefficientIntegrand
        exact (F.adaptedShellMultiplier_parameterContinuous j flavor q).mul
          continuous_const
      exact hcont.continuousAt.tendsto
  change Filter.Tendsto
    (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ q : ℝ × ℝ, dressedSourceAdaptedShellCoefficientIntegrand F y j flavor x q
          ∂(volume.prod volume))
    (𝓝 y₀)
    (𝓝 ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q : ℝ × ℝ,
        dressedSourceAdaptedShellCoefficientIntegrand F y₀ j flavor x q
          ∂(volume.prod volume)))
  exact hDCT.const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

end TiltedIsing.Impl.RG
