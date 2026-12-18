-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualSummation
import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import Mathlib.Analysis.SpecificLimits.Basic
import TiltedIsing.Impl.Transfer.LastModeMovingMatchedSmoothQuadrature
import Mathlib.Tactic

/-! # Infinite bulk density of the actual stopped logarithm's residual -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory Set Metric
open scoped ENNReal

private theorem lastMode_residual_integral_le
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2) {B : ℝ}
    (hB : 0 ≤ B) (hZ : 0 < Z)
    (hbound : ∀ k, ‖lastModePeriodicLogResidual D Z z j ν k‖ ≤
      B * |z| * Z⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let r := 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j
    ‖∫ k, lastModePeriodicLogResidual D Z z j ν k‖ ≤ 4 * B * |z| * Z⁻¹ * r^3 := by
  intro _ r
  let p := rgFourierProjection (D.shell.p ν)
  let f := lastModePeriodicLogResidual D Z z j ν
  have hr : 0 ≤ r := mul_nonneg (by positivity) (div_nonneg D.shell.dStar.property.le (by positivity))
  have hzero (k : FourierTorus) (hk : k ∉ closedBall p r) : f k = 0 := by
    let q := lastModeCenteredMomentum (k - p)
    have hd : r < ‖q‖ := by
      change r < ‖lastModeCenteredMomentum (k - p)‖
      rw [lastModeCenteredMomentum_norm_sub]
      exact lt_of_not_ge fun h => hk (mem_closedBall.mpr h)
    have hχ := (lastMode_adaptedCutoff_bounds D j q).2.2 hd
    change lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q = 0
    by_cases hq : q = 0 <;> simp [lastModeGridQuadraticLog, lastModeGridSmoothLog, hq, hχ]
  have hvol : volume.real (closedBall p r) = (min (2 * Real.pi) (2*r))^2 := by
    rw [← closedBall_prod_same, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      AddCircle.volume_closedBall, AddCircle.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), ← pow_two]
  have hfinite : (volume : Measure FourierTorus) (closedBall p r) < ∞ := measure_lt_top _ _
  change ‖∫ k, f k‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ (B * |z| * Z⁻¹ * r) * volume.real (closedBall p r) := by
      exact norm_setIntegral_le_of_norm_le_const hfinite (fun k hk =>
        (hbound k).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hk) (by positivity)))
    _ ≤ (B * |z| * Z⁻¹ * r) * (2*r)^2 := by
      rw [hvol]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) 2)
        (by positivity)
    _ = _ := by ring

/-- The residual's bulk tail uses the linear zero and the positive
normalization ratios, so the same estimate applies to the sampled history. -/
theorem lastMode_residualGrid_bulkTail_le_of_pointwise
    (D : AdaptedInfraredCutoffData) (Z : ℕ → ℝ) (hZ₀ : Z 0 = 1) (hZpos : ∀ k, 0 < Z k)
    {B I d η : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hd₀ : 0 ≤ d)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ I)
    (hd : D.shell.dStar.1 ≤ d) (hη : 0 ≤ η) (hηq : η ≤ 1 / 4) :
    let z k := Z (k + 1) / Z k - 1
    (∀ k, |z k| ≤ η) →
    (∀ j ν k, ‖lastModePeriodicLogResidual D (Z j) (z j) j ν k‖ ≤
      B * |z j| * (Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) →
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let density j := ∑ ν : Fin 2, ∫ k,
      lastModePeriodicLogResidual D (Z j) (z j) j ν k
    Summable (fun j => ‖density j‖) ∧
      ∀ J : ℕ, ‖∑' l, density (J + l)‖ ≤ (8 * B * I^3 * d * (4 / 3)) * η *
        (infraredScale D.shell J)^2 := by
  intro z hz hreg _ density
  let C := 8 * B * I^3 * d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let s := infraredScale D.shell
  have hz₁ (k : ℕ) : |z k| ≤ 1 / 4 := (hz k).trans hηq
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hscale (j : ℕ) : (Z j)⁻¹ * s j ≤ d := by
    have hlo := lastMode_referenceNormalization_lower_of_smallRatios Z hZ₀ hZpos j (fun k _ => hz₁ k)
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hlo) (hs j)).trans ?_
    refine le_trans ?_ hd
    change ((3 / 4 : ℝ)^j)⁻¹ * (D.shell.dStar.1 / (2 : ℝ)^j) ≤ _
    rw [div_eq_mul_inv D.shell.dStar.1, ← inv_pow (3 / 4 : ℝ) j, ← inv_pow (2 : ℝ) j, mul_left_comm, ← mul_pow]
    norm_num
    exact mul_le_of_le_one_right D.shell.dStar.property.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hbound (j : ℕ) : ‖density j‖ ≤ C * η * (s j)^2 := by
    have hsingle (ν : Fin 2) : ‖∫ k, lastModePeriodicLogResidual D (Z j) (z j) j ν k‖ ≤
        (4 * B * I^3 * d) * η * (s j)^2 := by
      have h := lastMode_residual_integral_le D (Z j) (z j) j ν hB
        (hZpos j)
        (hreg j ν)
      refine h.trans ?_
      change 4 * B * |z j| * (Z j)⁻¹ *
        ((2 * ‖D.A.symm.toContinuousLinearMap‖) * s j)^3 ≤ _
      calc
        _ ≤ 4 * B * |z j| * (Z j)⁻¹ * (I * s j)^3 := by
          have hZ : 0 < Z j := hZpos j
          have hs₀ := hs j
          gcongr
        _ = (4 * B * I^3 * (s j)^2) * (|z j| * ((Z j)⁻¹ * s j)) := by ring
        _ ≤ (4 * B * I^3 * (s j)^2) * (η * d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hz j) (hscale j)
            (mul_nonneg (inv_nonneg.mpr (hZpos j).le) (hs j)) hη)
            (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ ν : Fin 2, (4 * B * I^3 * d) * η * (s j)^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hsingle ν)
      _ = _ := by rw [Fin.sum_univ_two]; dsimp only [C]; ring
  have hpow (j l : ℕ) : (s (j + l))^2 = (s j)^2 * (1/4 : ℝ)^l := by
    have he : s (j + l) = s j / (2 : ℝ)^l := by simp only [s, infraredScale, pow_add, div_div]
    rw [he, div_pow, div_eq_mul_inv, ← pow_mul, mul_comm l 2, pow_mul, ← inv_pow]
    norm_num
  have hsum (j : ℕ) : Summable (fun l => C * η * (s (j + l))^2) := by
    simp_rw [hpow j, ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left _
  have htail (j : ℕ) := (hsum j).of_nonneg_of_le (fun l => norm_nonneg (density (j+l)))
    (fun l => hbound (j+l))
  refine ⟨by simpa only [zero_add] using htail 0, fun J => ?_⟩
  calc
    _ ≤ ∑' l, ‖density (J + l)‖ := norm_tsum_le_tsum_norm (htail J)
    _ ≤ ∑' l, C * η * (s (J + l))^2 :=
      (htail J).tsum_le_tsum (fun l => hbound (J+l)) (hsum J)
    _ = _ := by
      simp_rw [hpow J, ← mul_assoc, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
      ring

/-- The actual residual part of the quadratic normalization has an
absolutely summable bulk density. The omitted bulk tail is bounded by
the common ratio bound times the squared stopping scale
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The constants are for a fixed matched history. -/
theorem LastModeMatchedDispersion.residualGrid_bulkTail_le_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k, |z k| ≤ η) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let density j := ∑ ν : Fin 2, ∫ k,
        lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
      Summable (fun j => ‖density j‖) ∧
        ∀ J : ℕ, ‖∑' l, density (J + l)‖ ≤ K * η * (infraredScale M.infrared.shell J)^2 := by
  obtain ⟨ε, hε, B, hB, hreg⟩ := M.residual_regular_of_smallRatios
  let d := M.infrared.shell.dStar.1
  let I := 2 * ‖M.infrared.A.symm.toContinuousLinearMap‖
  have hd : 0 < d := M.infrared.shell.dStar.property
  have hI : 0 ≤ I := by dsimp [I]; positivity
  refine ⟨min ε (1 / 4), 8 * B * I^3 * d * (4 / 3), lt_min hε (by norm_num),
    by positivity, ?_⟩
  intro η hη hηε Z z hz
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact lastMode_residualGrid_bulkTail_le_of_pointwise M.infrared M.bulk.referenceNormalization
    hZ₀ M.bulk.referenceNormalization_pos hB.le hI hd.le le_rfl le_rfl hη
    (hηε.trans (min_le_right _ _)) hz
    (fun j ν => (hreg j (fun k _ => (hz k).trans (hηε.trans (min_le_left _ _))) ν).2.2)

/-- The omitted residual density tail has a bound uniform over the
matched exact-zero family, under a common ratio bound (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualGrid_bulkTail_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k, |z k| ≤ η) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let density j := ∑ ν : Fin 2, ∫ k,
        lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
      Summable (fun j => ‖density j‖) ∧
        ∀ J : ℕ, ‖∑' l, density (J + l)‖ ≤ K * η * (infraredScale M.infrared.shell J)^2 := by
  obtain ⟨ε, hε, B, hB, hreg⟩ := lastMode_residual_regular_of_matchedFamily F
  let I := 4 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hI : 0 ≤ I := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall).le)
  have h₀ : 0 ≤ F.s₀.1 := F.s₀.property.le
  refine ⟨min ε (1 / 4), 8 * B * I^3 * F.s₀.1 * (4 / 3), lt_min hε (by norm_num),
    by positivity, ?_⟩
  intro a β δ w Dk M hP η hη hηε Z z hz
  have hInv : 2 * ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP]
    refine (mul_le_mul_of_nonneg_left
      (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a) (by norm_num)).trans_eq ?_
    dsimp only [I]
    ring
  have hd : M.infrared.shell.dStar.1 = F.s₀.1 := by
    change M.infrared.shell.dStar.1 = (F.physicalSetup a).s0.1
    simpa only [infraredScale, pow_zero, div_one] using
      M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact lastMode_residualGrid_bulkTail_le_of_pointwise M.infrared M.bulk.referenceNormalization
    hZ₀ M.bulk.referenceNormalization_pos hB.le hI F.s₀.property.le hInv hd.le hη
    (hηε.trans (min_le_right _ _)) hz
    (fun j ν => (hreg a M hP j (fun k _ => (hz k).trans (hηε.trans (min_le_left _ _))) ν).2.2)

end TiltedIsing.Impl.Transfer
