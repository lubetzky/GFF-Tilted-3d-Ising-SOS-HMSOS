-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceShellFamily
public import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
public import TiltedIsing.Impl.RG.InfraredCovariance

import Mathlib.Tactic

/-!
# Source-derived shell controls for fixed-spatial continuity

The shell multipliers of the moving dressed family have a common integrable envelope. This
module derives that envelope from the bare source family and its uniform shell data
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped Topology

/-- A uniform shell family whose dispersion field is the physical dressed family itself.
The common radius is restricted to the chart on which the source's local dispersion identity
holds (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def DressedDispersionSourceFamilySmall.sourceLocalRadius
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  Classical.choose F.uniformBothZeroLowerBounds

theorem DressedDispersionSourceFamilySmall.sourceLocalRadius_spec
    (F : DressedDispersionSourceFamilySmall) :
    ∃ c : ℝ, 0 < F.sourceLocalRadius ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceLocalRadius →
          (c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionPlusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearPlus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) ∧
          (c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionMinusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearMinus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) := by
  exact Classical.choose_spec F.uniformBothZeroLowerBounds

noncomputable def DressedDispersionSourceFamilySmall.sourceLocalConstant
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  Classical.choose F.sourceLocalRadius_spec

theorem DressedDispersionSourceFamilySmall.sourceLocalConstant_spec
    (F : DressedDispersionSourceFamilySmall) :
    0 < F.sourceLocalRadius ∧ 0 < F.sourceLocalConstant ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceLocalRadius →
          (F.sourceLocalConstant * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionPlusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            F.sourceLocalConstant * momentumNorm q ≤
              ‖physicalDispersionLinearPlus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) ∧
          (F.sourceLocalConstant * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionMinusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            F.sourceLocalConstant * momentumNorm q ≤
              ‖physicalDispersionLinearMinus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖) := by
  exact Classical.choose_spec F.sourceLocalRadius_spec

noncomputable def DressedDispersionSourceFamilySmall.sourceZeroSeparation
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  Classical.choose F.uniformZeroSeparation

theorem DressedDispersionSourceFamilySmall.sourceZeroSeparation_spec
    (F : DressedDispersionSourceFamilySmall) :
    0 < F.sourceZeroSeparation ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
        F.sourceZeroSeparation ≤ momentumTorusDistance
          (Complex.equivRealProd
            (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1))
          (Complex.equivRealProd
            (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1)) := by
  exact Classical.choose_spec F.uniformZeroSeparation

noncomputable def DressedDispersionSourceFamilySmall.sourceShellFamilyData
    (F : DressedDispersionSourceFamilySmall) :
    UniformInfraredShellFamilyData (DressedSourceParameter F.s₀.1 F.bStar) := by
  let rho := min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))
  let r' := min F.sourceLocalRadius (rho / 2)
  have hrho : 0 < rho := by
    dsimp [rho]
    exact lt_min (by norm_num) (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
  have hr' : 0 < r' := by
    dsimp [r']
    exact lt_min F.sourceLocalConstant_spec.1 (by positivity)
  refine {
    dispersion := F.physicalShellDispersion
    localRadius := r'
    localConstant := F.sourceLocalConstant
    localRadius_pos := hr'
    localConstant_pos := F.sourceLocalConstant_spec.2.1
    localLowerBound := ?_
    zeroSeparation := F.sourceZeroSeparation
    zeroSeparation_pos := F.sourceZeroSeparation_spec.1
    zeroSeparation_le := ?_
    chi := F.source.chart.chi
    chi_gevreyTwo := F.source.cutoffGevreyTwo
    chi_even := F.source.cutoffEven
    chi_radial := F.source.chart.chi_radial
    chi_antitone := F.source.cutoffAntitone
    chi_one := F.source.chart.chi_one
    chi_zero := F.source.chart.chi_zero }
  · intro y flavor q hq
    have hqR : q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceLocalRadius := by
      exact Metric.ball_subset_ball (min_le_left F.sourceLocalRadius (rho / 2)) hq
    obtain ⟨⟨hDp, hLp⟩, ⟨hDm, hLm⟩⟩ :=
      F.sourceLocalConstant_spec.2.2 y q hqR
    fin_cases flavor
    · exact ⟨by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionPlusCenter] using hDp,
        by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionLinearPlusCLM_apply] using hLp⟩
    · exact ⟨by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionMinusCenter] using hDm,
        by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionLinearMinusCLM_apply] using hLm⟩
  · intro y
    have hsep := F.sourceZeroSeparation_spec.2 y
    simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
      physicalDispersionPoint, physicalDispersionPlusPoint, physicalDispersionPlusCenter,
      physicalDispersionMinusCenter, dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily, dressedDispersionFamilyChartPoint,
      Complex.equivRealProd] using hsep

/-- The physical shell at a parameter uses the source-derived common scale and the exact
physical dressed dispersion. -/
noncomputable def DressedDispersionSourceFamilySmall.sourceShellData
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : InfraredShellData :=
  uniformInfraredShellFamilyData.shell F.sourceShellFamilyData y

theorem DressedDispersionSourceFamilySmall.sourceShellFamilyData_dispersion
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    F.sourceShellFamilyData.dispersion y = F.physicalShellDispersion y := by
  simp [DressedDispersionSourceFamilySmall.sourceShellFamilyData]

theorem DressedDispersionSourceFamilySmall.sourceShellData_dStar
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (F.sourceShellData y).dStar = uniformInfraredShellScale F.sourceShellFamilyData := by
  exact uniformInfraredShellFamilyData.shell_dStar F.sourceShellFamilyData y

/-- The common chart radius recorded in the physical shell family. -/
theorem DressedDispersionSourceFamilySmall.sourceShellFamilyData_localRadius_le_chartRadius
    (F : DressedDispersionSourceFamilySmall) :
    F.sourceShellFamilyData.localRadius ≤
      min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
  change min F.sourceLocalRadius
      (min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) / 2) ≤
    min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))
  have hrho : 0 < min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) :=
    lt_min (by norm_num) (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
  calc
    _ ≤ min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) / 2 :=
      min_le_right _ _
    _ ≤ min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hrho]

/-- The zero physical parameter belongs to every source parameter ball. -/
noncomputable def dressedSourceZeroParameter
    (F : DressedDispersionSourceFamilySmall) : DressedSourceParameter F.s₀.1 F.bStar :=
  ⟨(0, (0, 0)), by
    have hpositive : 0 ≤ F.bStar * F.s₀.1 :=
      mul_nonneg F.bStar_pos.le F.s₀.property.le
    simpa [physicalChartParameterNorm] using hpositive⟩

/-- The physical shell scale is uniformly smaller than the source-derived local radius. -/
theorem DressedDispersionSourceFamilySmall.shellScale_le_localRadius
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) :
    infraredScale (F.sourceShellData y) j ≤ F.sourceShellFamilyData.localRadius / 16 := by
  have hscale := infraredScale_le_dStar (F.sourceShellData y) j
  have hstar : (F.sourceShellData y).dStar.1 =
      (uniformInfraredShellScale F.sourceShellFamilyData).1 := rfl
  have hmin : min 1 F.sourceShellFamilyData.localRadius ≤
      F.sourceShellFamilyData.localRadius := min_le_right _ _
  calc
    infraredScale (F.sourceShellData y) j ≤ (F.sourceShellData y).dStar.1 := hscale
    _ = (uniformInfraredShellScale F.sourceShellFamilyData).1 := hstar
    _ ≤ min 1 F.sourceShellFamilyData.localRadius / 16 := min_le_left _ _
    _ ≤ F.sourceShellFamilyData.localRadius / 16 := by exact div_le_div_of_nonneg_right hmin (by norm_num)

/-- The common majorant for a fixed scale and flavor: it is constant on the support ball of the
shell and zero outside. -/
noncomputable def dressedSourceShellEnvelope
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℝ :=
  (2 / (F.sourceShellFamilyData.localConstant *
      infraredScale (F.sourceShellData (dressedSourceZeroParameter F)) j)) *
    (Metric.closedBall (0 : ℝ × ℝ)
      (2 * infraredScale
        (F.sourceShellData (dressedSourceZeroParameter F)) j)).indicator
      (fun _ => 1) q

theorem DressedDispersionSourceFamilySmall.dressedSourceShellEnvelope_nonneg
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    0 ≤ dressedSourceShellEnvelope F j flavor q := by
  unfold dressedSourceShellEnvelope
  have hc : 0 < F.sourceShellFamilyData.localConstant :=
    F.sourceShellFamilyData.localConstant_pos
  have hs : 0 < infraredScale (F.sourceShellData (dressedSourceZeroParameter F)) j := by
    rw [infraredScale]
    exact div_pos (F.sourceShellData (dressedSourceZeroParameter F)).dStar.property
      (by positivity)
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ)
      (2 * infraredScale (F.sourceShellData (dressedSourceZeroParameter F)) j)
  · simp [dressedSourceShellEnvelope, hq]
    positivity
  · simp [dressedSourceShellEnvelope, hq]

/-- The common shell majorant is integrable because its support is a compact momentum ball. -/
theorem DressedDispersionSourceFamilySmall.dressedSourceShellEnvelope_integrable
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2) :
    Integrable (dressedSourceShellEnvelope F j flavor) (volume.prod volume) := by
  let s := infraredScale
    (F.sourceShellData (dressedSourceZeroParameter F)) j
  let C := 2 / (F.sourceShellFamilyData.localConstant * s)
  have hs : 0 < s := by
    dsimp [s]
    rw [infraredScale]
    exact div_pos (F.sourceShellData (dressedSourceZeroParameter F)).dStar.property
      (by positivity)
  have hC : 0 ≤ C := by
    dsimp [C]
    apply div_nonneg (by norm_num)
    exact mul_nonneg F.sourceShellFamilyData.localConstant_pos.le hs.le
  have hfinite : volume (Metric.closedBall (0 : ℝ × ℝ) (2 * s)) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  have hOn : IntegrableOn (fun _ : ℝ × ℝ => C)
      (Metric.closedBall (0 : ℝ × ℝ) (2 * s)) (volume.prod volume) :=
    integrableOn_const hfinite.ne
  have hIndicator := hOn.integrable_indicator measurableSet_closedBall
  have heq : dressedSourceShellEnvelope F j flavor =
      (Metric.closedBall (0 : ℝ × ℝ) (2 * s)).indicator (fun _ => C) := by
    funext q
    by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * s)
    · simp [dressedSourceShellEnvelope, s, C, hq]
    · simp [dressedSourceShellEnvelope, s, C, hq]
  rw [heq]
  exact hIndicator

/-- Every source-family shell multiplier is bounded by the same integrable majorant. -/
theorem DressedDispersionSourceFamilySmall.shellMultiplier_le_dressedSourceEnvelope
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) :
    ‖shellMultiplier (F.sourceShellData y) j flavor q‖ ≤
      dressedSourceShellEnvelope F j flavor q := by
  let D := F.sourceShellData y
  let D₀ := F.sourceShellData
    (dressedSourceZeroParameter F)
  let s := infraredScale D j
  let s₀ := infraredScale D₀ j
  have hscaleEq : s = s₀ := by rfl
  have hs : 0 < s := by
    dsimp [s]
    rw [infraredScale]
    exact div_pos D.dStar.property (by positivity)
  have hcutZero : infraredShellCutoff D j q = 0 → shellMultiplier D j flavor q = 0 := by
    intro hcut
    simp [shellMultiplier, hcut]
  by_cases hcut : infraredShellCutoff D j q = 0
  · rw [hcutZero hcut]
    have hnonneg := F.dressedSourceShellEnvelope_nonneg j flavor q
    simpa using hnonneg
  · have hwindow := infraredShellCutoff_ne_zero_implies_window D j q hcut
    have hball : q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceShellFamilyData.localRadius := by
      have hprod : ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
      have hupper : momentumNorm q ≤ 2 * s := hwindow.2
      have hsmall : 2 * s < F.sourceShellFamilyData.localRadius := by
        have hbound := F.shellScale_le_localRadius y j
        nlinarith [F.sourceShellFamilyData.localRadius_pos]
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt (hprod.trans hupper) hsmall
    have hlocal := F.sourceShellFamilyData.localLowerBound y flavor q hball
    have hlow : F.sourceShellFamilyData.localConstant * (s / 2) ≤
        ‖localDispersion D flavor q‖ := by
      have hhalf : s / 2 ≤ momentumNorm q := by
        have h := hwindow.1
        rw [infraredScale_succ D j] at h
        simpa [s] using h
      have hlocal' : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
          ‖D.D (D.p flavor + q)‖ := by
        simpa [D, DressedDispersionSourceFamilySmall.sourceShellData,
          uniformInfraredShellFamilyData.shell, F.sourceShellFamilyData_dispersion y] using hlocal.1
      change F.sourceShellFamilyData.localConstant * (s / 2) ≤
        ‖D.D (D.p flavor + q)‖
      calc
        F.sourceShellFamilyData.localConstant * (s / 2) =
            F.sourceShellFamilyData.localConstant * infraredScale D (j + 1) := by
              rw [infraredScale_succ]
        _ ≤ F.sourceShellFamilyData.localConstant * momentumNorm q :=
          mul_le_mul_of_nonneg_left hwindow.1
            (le_of_lt F.sourceShellFamilyData.localConstant_pos)
        _ ≤ ‖D.D (D.p flavor + q)‖ := hlocal'
    have hdenpos : 0 < ‖localDispersion D flavor q‖ := by
      have hleft : 0 < F.sourceShellFamilyData.localConstant * (s / 2) :=
        mul_pos F.sourceShellFamilyData.localConstant_pos (by positivity)
      exact lt_of_lt_of_le hleft hlow
    have hden : localDispersion D flavor q ≠ 0 := by
      intro hz
      simp [hz] at hdenpos
    have hnum := infraredShellCutoff_abs_le_one D j q
    have hratio : ‖shellMultiplier D j flavor q‖ ≤
        2 / (F.sourceShellFamilyData.localConstant * s) := by
      rw [shellMultiplier, dif_pos hden, norm_div, Complex.norm_real]
      calc
        |infraredShellCutoff D j q| / ‖localDispersion D flavor q‖ ≤
            1 / ‖localDispersion D flavor q‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ 1 / (F.sourceShellFamilyData.localConstant * (s / 2)) :=
          one_div_le_one_div_of_le
            (mul_pos F.sourceShellFamilyData.localConstant_pos (by positivity)) hlow
        _ = 2 / (F.sourceShellFamilyData.localConstant * s) := by
          field_simp [ne_of_gt F.sourceShellFamilyData.localConstant_pos, ne_of_gt hs]
    have hqclosed : q ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * s₀) := by
      have hupper : momentumNorm q ≤ 2 * s₀ := by
        calc
          momentumNorm q ≤ 2 * s := hwindow.2
          _ = 2 * s₀ := by rw [hscaleEq]
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (momentumProductNorm_le q).trans hupper
    rw [dressedSourceShellEnvelope]
    rw [Set.indicator_of_mem hqclosed]
    simpa [D, D₀, s, s₀, hscaleEq] using hratio

/-- The shell family stores exactly the physical dressed symbol and its two physical centers. -/
theorem DressedDispersionSourceFamilySmall.sourceShellData_D_eq
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (F.sourceShellData y).D =
      physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y) := by
  change (F.sourceShellFamilyData.dispersion y).D =
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y)
  rw [F.sourceShellFamilyData_dispersion y]
  simp [DressedDispersionSourceFamilySmall.physicalShellDispersion,
    dressedDispersionSourceFamilySetup, dressedSourceSetupAt]

theorem DressedDispersionSourceFamilySmall.sourceShellData_p_eq
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (flavor : Fin 2) :
    (F.sourceShellData y).p flavor = Complex.equivRealProd
      (physicalDispersionPoint (dressedDispersionSourceFamilySetup F.toSourceFamily y) flavor) := by
  change (F.sourceShellFamilyData.dispersion y).p flavor = _
  rw [F.sourceShellFamilyData_dispersion y]
  simp [DressedDispersionSourceFamilySmall.physicalShellDispersion,
    physicalDispersionPoint, dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
    Complex.equivRealProd]

/-- The cutoff multiplier itself is independent of the moving parameter: the shell family uses
one fixed profile and one canonical common scale. -/
theorem DressedDispersionSourceFamilySmall.physicalShellCutoff_parameter_eq
    (F : DressedDispersionSourceFamilySmall)
    (y z : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (q : ℝ × ℝ) :
    infraredShellCutoff (F.sourceShellData y) j q =
      infraredShellCutoff (F.sourceShellData z) j q := by
  have hchi : (F.sourceShellData y).chi = (F.sourceShellData z).chi := rfl
  have hstar : (F.sourceShellData y).dStar = (F.sourceShellData z).dStar := by
    rw [F.sourceShellData_dStar y, F.sourceShellData_dStar z]
  simp [infraredShellCutoff, infraredScale, hchi, hstar]

/-- A nonzero shell cutoff places its momentum in the common local chart, where the shell
dispersion has a uniform positive lower bound. -/
theorem DressedDispersionSourceFamilySmall.shellLocalDispersion_ne_zero
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ)
    (hcut : infraredShellCutoff (F.sourceShellData (dressedSourceZeroParameter F)) j q ≠ 0) :
    localDispersion (F.sourceShellData y) flavor q ≠ 0 := by
  have hcutEq : infraredShellCutoff (F.sourceShellData y) j q =
      infraredShellCutoff (F.sourceShellData (dressedSourceZeroParameter F)) j q := by
    exact F.physicalShellCutoff_parameter_eq y (dressedSourceZeroParameter F) j q
  have hcutY : infraredShellCutoff (F.sourceShellData y) j q ≠ 0 := by
    rw [hcutEq]
    exact hcut
  have hwindow := infraredShellCutoff_ne_zero_implies_window (F.sourceShellData y) j q hcutY
  have hscale := F.shellScale_le_localRadius y j
  have hball : q ∈ Metric.ball (0 : ℝ × ℝ) F.sourceShellFamilyData.localRadius := by
    have hprod : ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
    have hsmall : momentumNorm q ≤ 2 * infraredScale (F.sourceShellData y) j := hwindow.2
    have hradius : 2 * infraredScale (F.sourceShellData y) j <
        F.sourceShellFamilyData.localRadius := by
      nlinarith [hscale, F.sourceShellFamilyData.localRadius_pos]
    simpa [Metric.mem_ball, dist_eq_norm] using (hprod.trans hsmall).trans_lt hradius
  have hlocal := F.sourceShellFamilyData.localLowerBound y flavor q hball
  have hqpos : 0 < momentumNorm q := by
    have hs : 0 < infraredScale (F.sourceShellData y) j := by
      rw [infraredScale]
      exact div_pos (F.sourceShellData y).dStar.property (by positivity)
    have hhalf : infraredScale (F.sourceShellData y) j / 2 ≤ momentumNorm q := by
      have h := hwindow.1
      rw [infraredScale_succ (F.sourceShellData y) j] at h
      simpa using h
    exact lt_of_lt_of_le (by positivity) hhalf
  have hnormpos : 0 < ‖localDispersion (F.sourceShellData y) flavor q‖ := by
    have hpos := mul_pos F.sourceShellFamilyData.localConstant_pos hqpos
    have hlocalD : F.sourceShellFamilyData.localConstant * momentumNorm q ≤
        ‖localDispersion (F.sourceShellData y) flavor q‖ := by
      simpa [localDispersion, DressedDispersionSourceFamilySmall.sourceShellData,
        uniformInfraredShellFamilyData.shell,
        F.sourceShellFamilyData_dispersion y] using hlocal.1
    exact lt_of_lt_of_le hpos hlocalD
  exact norm_pos_iff.mp hnormpos

/-- On the support of a fixed shell, the local dressed denominator is continuous in the moving
parameter. The plus case is the source local formula; the minus case follows by conjugation. -/
theorem DressedDispersionSourceFamilySmall.shellLocalDispersion_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ)
    (hcut : infraredShellCutoff (F.sourceShellData (dressedSourceZeroParameter F)) j q ≠ 0) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      localDispersion (F.sourceShellData y) flavor q := by
  have hwindow := infraredShellCutoff_ne_zero_implies_window
    (F.sourceShellData (dressedSourceZeroParameter F)) j q hcut
  have hscale := F.shellScale_le_localRadius (dressedSourceZeroParameter F) j
  have hsmall : momentumNorm q < min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
    have hq : momentumNorm q ≤ 2 * infraredScale
        (F.sourceShellData (dressedSourceZeroParameter F)) j := hwindow.2
    have hstrict : 2 * infraredScale
        (F.sourceShellData (dressedSourceZeroParameter F)) j <
        F.sourceShellFamilyData.localRadius := by
      nlinarith [hscale, F.sourceShellFamilyData.localRadius_pos]
    have hradius := F.sourceShellFamilyData_localRadius_le_chartRadius
    have hchart : F.sourceShellFamilyData.localRadius ≤ min 1
        (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
      simpa [dressedSourceChartControl] using hradius
    exact lt_of_le_of_lt hq (hstrict.trans_le hchart)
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
    rw [hlocal]
    rw [← harg]
    rw [hconj]
    have hformula := F.plus_localFormula y (-q.1, -q.2)
      (by simpa [momentumNorm] using hsmall)
    simpa [Py, P] using congrArg star hformula
  fin_cases flavor
  · exact (hplusCont q).congr fun y => (hplusEq y).symm
  · exact (continuous_star.comp (hplusCont (-q.1, -q.2))).congr fun y => (hminusEq y).symm

/-- Every fixed shell multiplier depends continuously on the source parameter. -/
theorem DressedDispersionSourceFamilySmall.shellMultiplier_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      shellMultiplier (F.sourceShellData y) j flavor q := by
  let y₀ := dressedSourceZeroParameter F
  have hcutEq (y : DressedSourceParameter F.s₀.1 F.bStar) :
      infraredShellCutoff (F.sourceShellData y) j q =
        infraredShellCutoff (F.sourceShellData y₀) j q := by
    exact F.physicalShellCutoff_parameter_eq y y₀ j q
  by_cases hcut : infraredShellCutoff (F.sourceShellData y₀) j q = 0
  · have hzero (y : DressedSourceParameter F.s₀.1 F.bStar) :
        shellMultiplier (F.sourceShellData y) j flavor q = 0 := by
      simp [shellMultiplier, hcutEq y, hcut]
    exact continuous_const.congr fun y => (hzero y).symm
  · have hden (y : DressedSourceParameter F.s₀.1 F.bStar) :
        localDispersion (F.sourceShellData y) flavor q ≠ 0 :=
      F.shellLocalDispersion_ne_zero y j flavor q (by simpa [hcutEq y] using hcut)
    have hdencont := F.shellLocalDispersion_parameterContinuous j flavor q hcut
    have hrecip : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (localDispersion (F.sourceShellData y) flavor q)⁻¹ := hdencont.inv₀ hden
    have hmul : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (infraredShellCutoff (F.sourceShellData y) j q : ℂ) *
          (localDispersion (F.sourceShellData y) flavor q)⁻¹ := by
      have hnum : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
          (infraredShellCutoff (F.sourceShellData y) j q : ℂ) :=
        continuous_const.congr fun y => congrArg Complex.ofReal (hcutEq y).symm
      exact hnum.mul hrecip
    apply hmul.congr
    intro y
    simp [shellMultiplier, hden y, div_eq_mul_inv]

/-- A fixed physical shell multiplier is continuous in momentum by the proved shell regularity. -/
theorem DressedDispersionSourceFamilySmall.shellMultiplier_momentumContinuous
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (j : ℕ) (flavor : Fin 2) :
    Continuous fun q => shellMultiplier (F.sourceShellData y) j flavor q :=
  (shellMultiplier_contDiff (F.sourceShellData y) j flavor).continuous

/-- The Fourier integrand for one source-derived physical shell coefficient. -/
private theorem dressedSourcePhysicalMomentumCharacter_continuous (x : ℤ × ℤ) :
    Continuous (physicalMomentumCharacter x) := by
  unfold physicalMomentumCharacter
  fun_prop

private theorem dressedSourcePhysicalMomentumCharacter_norm
    (x : ℤ × ℤ) (q : ℝ × ℝ) :
    ‖physicalMomentumCharacter x q‖ = 1 := by
  unfold physicalMomentumCharacter
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- The local cutoff is jointly continuous in the source parameter and its displacement. -/
theorem DressedDispersionSourceFamilySmall.adaptedCutoff_jointContinuous
    (F : DressedDispersionSourceFamilySmall) :
    Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionAdaptedCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter z.1)) z.2 := by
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
  have hfirst : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      (physicalDispersionLinearCoefficient (P z.1)).1 := continuous_fst.comp hcoeffPair
  have hsecond : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      (physicalDispersionLinearCoefficient (P z.1)).2 := continuous_snd.comp hcoeffPair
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
  have hscaled : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      ((physicalDispersionCoordinateMap (P z.1) z.2).1 / F.s₀.1,
        (physicalDispersionCoordinateMap (P z.1) z.2).2 / F.s₀.1) := by
    exact ((continuous_fst.comp hcoord).div_const F.s₀.1).prodMk
      ((continuous_snd.comp hcoord).div_const F.s₀.1)
  have hchi : Continuous F.source.chart.chi := F.source.cutoffGevreyTwo.1.continuous
  change Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
    F.source.chart.chi
      ((physicalDispersionCoordinateMap (P z.1) z.2).1 / F.s₀.1,
        (physicalDispersionCoordinateMap (P z.1) z.2).2 / F.s₀.1)
  exact hchi.comp hscaled

noncomputable def dressedSourceShellCoefficientIntegrand
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  shellMultiplier (F.sourceShellData y) j flavor q * physicalMomentumCharacter x q

/-- The normalized fixed-spatial coefficient of a source-derived physical shell covariance. -/
noncomputable def dressedSourceShellSpatialMatrixElement
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    ∫ q : ℝ × ℝ, dressedSourceShellCoefficientIntegrand F y j flavor x q
      ∂(volume.prod volume)

/-- This source coefficient is the infrared shell covariance stored by the shell record. -/
theorem DressedDispersionSourceFamilySmall.dressedSourceShellSpatialMatrixElement_eq_covariance
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    dressedSourceShellSpatialMatrixElement F y j flavor x =
      shellCovariance (F.sourceShellData y) j flavor x := by
  simp [dressedSourceShellSpatialMatrixElement, dressedSourceShellCoefficientIntegrand,
    physicalMomentumCharacter, shellCovariance, shellInverseFourier]

/-- Every fixed spatial coefficient of each physical infrared shell is continuous in the source
parameter, directly from the derived common integrable envelope and pointwise multiplier
continuity (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.dressedSourceShellSpatialMatrixElement_continuous
    (F : DressedDispersionSourceFamilySmall) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedSourceShellSpatialMatrixElement F y j flavor x := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hDCT : Filter.Tendsto
      (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        ∫ q : ℝ × ℝ, dressedSourceShellCoefficientIntegrand F y j flavor x q
          ∂(volume.prod volume))
      (𝓝 y₀)
      (𝓝 (∫ q : ℝ × ℝ, dressedSourceShellCoefficientIntegrand F y₀ j flavor x q
        ∂(volume.prod volume))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := dressedSourceShellEnvelope F j flavor) (μ := volume.prod volume)
    · filter_upwards with y
      have hmeas : Measurable fun q : ℝ × ℝ =>
          dressedSourceShellCoefficientIntegrand F y j flavor x q := by
        unfold dressedSourceShellCoefficientIntegrand
        exact (F.shellMultiplier_momentumContinuous y j flavor).measurable.mul
          (dressedSourcePhysicalMomentumCharacter_continuous x).measurable
      exact hmeas.aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with q
      calc
        ‖dressedSourceShellCoefficientIntegrand F y j flavor x q‖ =
            ‖shellMultiplier (F.sourceShellData y) j flavor q‖ := by
              simp [dressedSourceShellCoefficientIntegrand,
                dressedSourcePhysicalMomentumCharacter_norm]
        _ ≤ dressedSourceShellEnvelope F j flavor q :=
          F.shellMultiplier_le_dressedSourceEnvelope y j flavor q
    · exact F.dressedSourceShellEnvelope_integrable j flavor
    · filter_upwards with q
      have hcont : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
          dressedSourceShellCoefficientIntegrand F y j flavor x q := by
        unfold dressedSourceShellCoefficientIntegrand
        exact (F.shellMultiplier_parameterContinuous j flavor q).mul continuous_const
      exact hcont.continuousAt.tendsto
  change Filter.Tendsto
    (fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ q : ℝ × ℝ, dressedSourceShellCoefficientIntegrand F y j flavor x q
          ∂(volume.prod volume))
    (𝓝 y₀)
    (𝓝 ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q : ℝ × ℝ, dressedSourceShellCoefficientIntegrand F y₀ j flavor x q
        ∂(volume.prod volume)))
  exact hDCT.const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

end TiltedIsing.Impl.RG
