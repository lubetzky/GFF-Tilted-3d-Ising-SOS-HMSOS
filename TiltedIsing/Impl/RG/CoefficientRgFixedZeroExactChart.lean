-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroPhysicalChart
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroWeightBudget
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroCorrectionC3
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # The exact two-zero family on the compact tuning chart -/

public section

namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Transfer

private theorem fixedZeroExactChart_support
    (E : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter E.s₀.val E.bStar) :
    ∃ R : ℝ, 0 ≤ R ∧ R < Real.pi ∧
      ∀ q, R < momentumNorm q → physicalDispersionAdaptedCutoff (E.physicalSetup y) q = 0 := by
  let F := E.toSmall.toSourceFamily
  let B := dressedSourceChartControl E.source
  let R := B.matrixBound * F.s₀.val
  have hB : 0 < B.matrixBound := B.matrixBound_pos
  have hε := dressedSourceContinuityEpsilon_spec E.source
  have hs : F.s₀.val ≤ B.scaleBound := F.s₀_small.trans hε.2.1
  have hb : F.bStar ≤ B.scaleBound := F.bStar_small.trans hε.2.1
  have hR : R < Real.pi := by
    have hcap := F.s₀_small.trans (dressedSourceContinuityEpsilon_support_scale E.source)
    calc
      R ≤ B.matrixBound * (Real.pi / (B.matrixBound + 1)) :=
        mul_le_mul_of_nonneg_left hcap hB.le
      _ = Real.pi * (B.matrixBound / (B.matrixBound + 1)) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left
        ((div_lt_one₀ (by positivity)).mpr (lt_add_one _)) Real.pi_pos
      _ = Real.pi := mul_one _
  refine ⟨R, mul_nonneg hB.le F.s₀.property.le, hR, ?_⟩
  intro q hq
  let yF : DressedSourceParameter F.s₀.val F.bStar := ⟨y.val, y.property⟩
  change physicalDispersionAdaptedCutoff (dressedDispersionSourceFamilySetup F yF) q = 0
  rw [dressedDispersionSourceFamilySetup_cutoff_eq F yF q]
  by_contra hn
  exact (not_lt_of_ge (B.plusSupport F.s₀.val F.s₀.property hs
    F.bStar F.bStar_pos hb y.val y.property q hn)) hq

/-- The compact weight chart of fixed-zero tuning has a common scale
threshold. For any cutoff and radius below that threshold, the whole
physical matching ball has the prescribed two zeros and the combined
weight and dispersion deviation is linear in the actual jet. Each setup
uses the bare data of its chart weight and has the bare differential at
the prescribed point minus the first-order jet (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroExactChart_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ (r : ℝ) (hr : 0 < r),
      ∃ W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights,
        Continuous (fun t => coefficientRgLiquidWeightCoordinates (W t)) ∧
        (∀ ρ : K, W (ρ, ⟨0, Metric.mem_closedBall_self hr.le⟩) =
          coefficientRgOrientedFreeWeights ρ) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ (s : {u : ℝ // 0 < u}) (b : ℝ),
          s.val ≤ a → 0 < b → b ≤ a →
          ∃ C : ℝ, 0 < C ∧
          ∀ (ρ : K) (y : DressedSourceParameter s.val b),
            ∃ z : Metric.closedBall (0 : ℂ) r, (z : ℂ) = (s.val : ℂ) * y.val.1 ∧
            let w := W (ρ, z)
            let B := kasteleynDressedDispersionSourceData w
            ∃ hy : y.val ∈ physicalParameterChartDomain B.chart.D (B.chart.p 0)
                (B.chart.simpleZero 0) s,
              let P := dressedSourceSetupAt B s y.val hy
              physicalDispersionPlusPoint P =
                physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ) ∧
              physicalDispersionLinearCoefficient P =
                bareGradientCoordinates P.D
                  (physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ)) - y.val.2 ∧
              (∀ k ∈ momentumSquare,
                physicalDressedDispersion P k = 0 ↔
                  k = coefficientRgOrientedFermiMomentum ρ ∨
                  k = -coefficientRgOrientedFermiMomentum ρ) ∧
              ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
                coefficientRgLiquidWeightRatioDistance w ρ +
                  CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
                    C * physicalChartParameterNorm y.val := by
  obtain ⟨r, hr, W, hW, hW₀, ε, hε, hchart⟩ :=
    coefficientRgFixedZeroPhysicalChart_of_isCompact K hK
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcompact : IsCompact (coefficientRgLiquidWeightCoordinates '' range W) := by
    rw [← range_comp]
    exact isCompact_range hW
  let U : CoefficientRgCompactLiquidWeightSet := ⟨range W, hcompact⟩
  obtain ⟨_, _, sz, _, _, hsz, hscale⟩ := kasteleynDressedSourceScales_uniform U
  obtain ⟨Cw, hCw, hweight⟩ := coefficientRgFixedZeroWeightRatioDistance_uniform K hK U
  let a := min 1 (min r (min ε sz))
  have ha : 0 < a := lt_min one_pos (lt_min hr (lt_min hε hsz))
  refine ⟨r, hr, W, hW, hW₀, a, ha, ?_⟩
  intro s b hs hb hba
  obtain ⟨Cd, hCd, hdev⟩ := coefficientRgFixedZeroDispersionDeviation_le_of_chartSupport s.val
  refine ⟨6 * Cw * s.val + Cd,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hCw.le) s.property.le) hCd, ?_⟩
  intro ρ y
  have hs1 : s.val ≤ 1 := hs.trans (min_le_left _ _)
  have hbs : b * s.val ≤ b := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs1)]
  have hnorm : ‖(s.val : ℂ) * y.val.1‖ ≤ b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.le]
    calc
      s.val * ‖y.val.1‖ ≤ 1 * ‖y.val.1‖ :=
        mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ ≤ physicalChartParameterNorm y.val := by
        rw [one_mul]
        exact (norm_fst_le _).trans (physicalChartParameter_norm_le_chartNorm _)
      _ ≤ b * s.val := y.property
      _ ≤ b := hbs
  have har : a ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hasz : a ≤ sz := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let z : Metric.closedBall (0 : ℂ) r :=
    ⟨(s.val : ℂ) * y.val.1, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm.trans (hba.trans har)⟩
  let w := W (ρ, z)
  obtain ⟨Wt, _, _, hEq⟩ := hscale w (mem_range_self (ρ, z))
  let E : DressedDispersionSourceExactZeroFamily :=
    { source := ⟨kasteleynDressedDispersionSourceData w, Wt⟩
      s₀ := s
      bStar := b
      bStar_pos := hb
      s₀_small := (hs.trans hasz).trans_eq hEq.symm
      bStar_small := (hba.trans hasz).trans_eq hEq.symm }
  obtain ⟨hy, hp, hℓ⟩ := hchart (ρ, z) (hnorm.trans (hba.trans haε)) s y.val rfl
  have hP : E.physicalSetup y =
      dressedSourceSetupAt (kasteleynDressedDispersionSourceData w) s y.val hy := rfl
  have hp' : physicalDispersionPlusPoint (E.physicalSetup y) =
      physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ) := hP.symm ▸ hp
  refine ⟨z, rfl, hy, hp, hℓ, ?_, ?_⟩
  · rw [← hP]
    exact coefficientRgFixedZero_zeroSet_of_exactZeroFamily E y ρ hp'
  intro j hj k _
  let P := dressedSourceSetupAt (kasteleynDressedDispersionSourceData w) s y.val hy
  have hμ : P.mu = kasteleynSymbol w := funext (kasteleynBareDispersion_plane w)
  have hval : kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) =
      (s.val : ℂ) * y.val.1 := by
    let I := physicalParameterLocalInverseData P.D P.p0 P.hp0
    have he := I.rightInverse _ hy
    change P.D.μ (physicalDispersionPlusPoint P) = _ at he
    rw [hp] at he
    exact (congrFun hμ _).symm.trans he
  have hychart : ‖y.val‖ ≤ physicalChartParameterNorm y.val :=
    physicalChartParameter_norm_le_chartNorm _
  have hweight' : coefficientRgLiquidWeightRatioDistance w ρ ≤
      Cw * s.val * physicalChartParameterNorm y.val := by
    calc
      _ ≤ Cw * ‖kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ)‖ :=
        hweight ρ ρ.property w (mem_range_self (ρ, z))
      _ = Cw * s.val * ‖y.val.1‖ := by
        rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((norm_fst_le _).trans hychart) (mul_nonneg hCw.le s.property.le)
  have hy1 : ‖y.val‖ ≤ 1 :=
    hychart.trans (y.property.trans (hbs.trans (hba.trans (min_le_left _ _))))
  have hlin : ‖physicalDispersionLinearCoefficient P‖ ≤ 2 := by
    have hbare := kasteleynBareGradientCoordinates_norm_le w
      (physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ))
    rw [hℓ]
    refine (norm_sub_le _ _).trans ((add_le_add hbare ((norm_snd_le _).trans hy1)).trans_eq ?_)
    norm_num
  have hsupport := hP ▸ fixedZeroExactChart_support E y
  have hdev' := hdev P w ρ rfl rfl hμ hlin hsupport j hj k
  change CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
    5 * coefficientRgLiquidWeightRatioDistance w ρ + Cd * ‖y.val‖ at hdev'
  calc
    _ ≤ 6 * coefficientRgLiquidWeightRatioDistance w ρ + Cd * ‖y.val‖ := by
      change coefficientRgLiquidWeightRatioDistance w ρ +
        CoefficientRgDressedDispersionC3Deviation P ρ j k ≤ _
      linarith
    _ ≤ (6 * Cw * s.val + Cd) * physicalChartParameterNorm y.val := by
      calc
        _ ≤ 6 * (Cw * s.val * physicalChartParameterNorm y.val) +
            Cd * physicalChartParameterNorm y.val :=
          add_le_add (mul_le_mul_of_nonneg_left hweight' (by norm_num))
            (mul_le_mul_of_nonneg_left hychart hCd.le)
        _ = _ := by ring

end TiltedIsing.Impl.RG
