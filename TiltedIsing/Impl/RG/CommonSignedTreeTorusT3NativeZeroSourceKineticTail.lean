-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceResidualGrid
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import Mathlib.Tactic

/-! # Absolute bulk tail of the complex native kinetic density -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer MeasureTheory Set Metric Weak51
open scoped ENNReal

/-- The complete native kinetic log in periodic coordinates, with the
smooth value retained at an exact selected zero. -/
@[expose] noncomputable def physicalT3NativePeriodicKineticLog
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (w : Fin 2) (k : FourierTorus) : ℂ :=
  let q := lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p w))
  Complex.log (1 + z * (nativeAdaptedInfraredCutoff D j q : ℂ)) +
    physicalT3NativePeriodicKineticResidual D j z Z w k

/-- The two-flavour bulk density of the outgoing native kinetic log.
The usual reciprocal area normalization is outside this density. -/
@[expose] noncomputable def physicalT3NativeKineticDensity
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℂ) (j : ℕ) : ℂ :=
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ∑ w : Fin 2, ∫ k : FourierTorus, physicalT3NativePeriodicKineticLog D (j + 1) (z (j+1)) (Z j) w k

/-- The native complex kinetic density has an absolutely summable
bulk tail of order the square of the stopping scale. The residual
takes the same complex normalization as the smooth log. -/
theorem physicalT3_nativeKineticDensity_tail_le_of_pointwiseResidual
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℂ) {B Imax S ε : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ Imax) (hS : 0 ≤ S)
    (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Imax)
    (hz : ∀ j, ‖z (j + 1)‖ ≤ ε)
    (hscale : ∀ j, ‖Z j‖⁻¹ * infraredScale D.shell (j + 1) ≤ S)
    (hpoint : ∀ j w k, ‖physicalT3NativePeriodicKineticResidual D (j+1) (z (j+1)) (Z j) w k‖ ≤
      B * ‖z (j+1)‖ * ‖Z j‖⁻¹ * dist k (rgFourierProjection (D.shell.p w))) :
    let density := physicalT3NativeKineticDensity D z Z
    Summable (fun j => ‖density j‖) ∧
      ∀ J, ‖∑' l, density (J + l)‖ ≤
        (8 * (2 + B * Imax * S) * Imax^2 * (4/3)) * ε *
          (infraredScale D.shell (J + 1))^2 := by
  intro density
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let s j := infraredScale D.shell (j + 1)
  let C := 8 * (2 + B * Imax * S) * Imax^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hbound (j : ℕ) : ‖density j‖ ≤ C * ε * (s j)^2 := by
    have hsingle (w : Fin 2) :
        ‖∫ k : FourierTorus, physicalT3NativePeriodicKineticLog D (j+1) (z (j+1)) (Z j) w k‖ ≤
          (4 * (2 + B * Imax * S) * Imax^2) * ε * (s j)^2 := by
      let f := physicalT3NativePeriodicKineticLog D (j+1) (z (j+1)) (Z j) w
      let p := rgFourierProjection (D.shell.p w)
      let R := Imax * s j
      have hR : 0 ≤ R := mul_nonneg hI (hs j)
      let χ (k : FourierTorus) :=
        nativeAdaptedInfraredCutoff D (j+1) (lastModeCenteredMomentum (k - p))
      have hχ (k : FourierTorus) : 0 ≤ χ k ∧ χ k ≤ 1 :=
        ⟨(lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) (j+1) _).1,
          (lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) (j+1) _).2.1⟩
      have hzero (k : FourierTorus) (hk : k ∉ closedBall p R) : f k = 0 := by
        have hdist : R < dist k p := lt_of_not_ge fun he => hk (mem_closedBall.mpr he)
        have hcut : χ k = 0 := by
          apply (lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) (j+1) _).2.2
          rw [lastModeCenteredMomentum_norm_sub]
          exact (mul_le_mul_of_nonneg_right hInv (hs j)).trans_lt hdist
        change Complex.log (1 + z (j+1) * (χ k : ℂ)) +
          (Complex.log (1 + (z (j+1) * (χ k : ℂ)) / _) -
            Complex.log (1 + z (j+1) * (χ k : ℂ))) = 0
        simp [hcut]
      have hval (k : FourierTorus) (hk : k ∈ closedBall p R) :
          ‖f k‖ ≤ (2 + B * Imax * S) * ε := by
        have hu : ‖z (j+1) * (χ k : ℂ)‖ ≤ ‖z (j+1)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ k).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hχ k).2
        have hh := witnessLog_one_add_sub_le
          (u := z (j+1) * (χ k : ℂ)) (v := 0)
          (hu.trans ((hz j).trans (hεq.trans (by norm_num)))) (by norm_num)
        simp only [add_zero, Complex.log_one, sub_zero] at hh
        have hr := (hpoint j w k).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hk) (by positivity))
        change ‖Complex.log (1 + z (j+1) * (χ k : ℂ)) +
          physicalT3NativePeriodicKineticResidual D (j+1) (z (j+1)) (Z j) w k‖ ≤ _
        have hr' : B * ‖z (j+1)‖ * ‖Z j‖⁻¹ * R ≤ B * Imax * (ε * S) := by
          dsimp only [R]
          rw [show B * ‖z (j+1)‖ * ‖Z j‖⁻¹ * (Imax * s j) =
            B * Imax * (‖z (j+1)‖ * (‖Z j‖⁻¹ * s j)) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hz j) (hscale j)
            (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hs j)) hε) (mul_nonneg hB hI)
        calc
          _ ≤ ‖Complex.log (1 + z (j+1) * (χ k : ℂ))‖ +
              ‖physicalT3NativePeriodicKineticResidual D (j+1) (z (j+1)) (Z j) w k‖ :=
            norm_add_le _ _
          _ ≤ 2 * ε + B * Imax * (ε * S) := add_le_add
            (hh.trans (mul_le_mul_of_nonneg_left (hu.trans (hz j)) (by norm_num))) (hr.trans hr')
          _ = _ := by ring
      have hvol : volume.real (closedBall p R) = (min (2 * Real.pi) (2 * R))^2 := by
        rw [← closedBall_prod_same, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
          AddCircle.volume_closedBall, AddCircle.volume_closedBall, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), ← pow_two]
      change ‖∫ k, f k‖ ≤ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      calc
        _ ≤ ((2 + B * Imax * S) * ε) * volume.real (closedBall p R) :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hval
        _ ≤ ((2 + B * Imax * S) * ε) * (2 * R)^2 := by
          rw [hvol]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2) (by positivity)
        _ = _ := by dsimp only [R]; ring
    change ‖∑ w : Fin 2, ∫ k : FourierTorus, _‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => hsingle w).trans_eq ?_)
    rw [Fin.sum_univ_two]
    dsimp only [C]
    ring
  have hpow (j l : ℕ) : (s (j + l))^2 = (s j)^2 * (1/4 : ℝ)^l := by
    have he : s (j + l) = s j / (2 : ℝ)^l := by
      simp only [s, infraredScale, pow_add, div_div]
      rw [mul_right_comm ((2 : ℝ)^j) ((2 : ℝ)^l) ((2 : ℝ)^1)]
    rw [he, div_pow, div_eq_mul_inv, ← pow_mul, mul_comm l 2, pow_mul, ← inv_pow]
    norm_num
  have hsum (j : ℕ) : Summable (fun l => C * ε * (s (j + l))^2) := by
    simp_rw [hpow j, ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left _
  have htail (j : ℕ) := (hsum j).of_nonneg_of_le (fun l => norm_nonneg (density (j+l)))
    (fun l => hbound (j+l))
  refine ⟨by simpa only [zero_add] using htail 0, fun J => ?_⟩
  calc
    _ ≤ ∑' l, ‖density (J + l)‖ := norm_tsum_le_tsum_norm (htail J)
    _ ≤ ∑' l, C * ε * (s (J + l))^2 :=
      (htail J).tsum_le_tsum (fun l => hbound (J+l)) (hsum J)
    _ = _ := by
      simp_rw [hpow J, ← mul_assoc, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
      dsimp only [C, s]
      ring

/-- The complete complex native bulk tail follows from common chart
and history bounds. The pointwise residual is evaluated on the
periodic centered support, including its exact zero at the center. -/
theorem physicalT3_nativeKineticDensity_tail_le_of_chartBounds
    (M c L U Imax S : ℝ) (hM : 0 < M) (hc : 0 < c) (hL : 0 < L)
    (hU : 0 ≤ U) (hI : 0 ≤ Imax) (hS : 0 ≤ S) :
    let A := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ C ≥ 0, ∀ (D : AdaptedInfraredCutoffData),
      ‖D.A.toContinuousLinearMap‖ ≤ U →
      2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Imax →
      (∀ x, ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion D.shell w q‖) →
      (∀ w, ‖D.shell.differential w‖ ≤ L) →
      ∀ (z Z : ℕ → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 4 →
      let s j := infraredScale D.shell (j+1)
      (∀ j, ‖z (j+1)‖ ≤ ε ∧ Z j ≠ 0 ∧ s j ≤ S * ‖Z j‖ ∧
        A * Imax * s j ≤ ‖Z j‖ / 2 ∧
        (∀ w, Imax * s j < shellLocalRadius D.shell.toShellDispersionData w)) →
      let density := physicalT3NativeKineticDensity D z Z
      Summable (fun j => ‖density j‖) ∧
        ∀ J, ‖∑' l, density (J+l)‖ ≤ C * ε * (s J)^2 := by
  intro A
  obtain ⟨B, hB, hJ⟩ := physicalT3_nativeKineticResidual_jets_of_chartBounds
    M c L U Imax S hM hc hL hU hI hS
  refine ⟨8 * (2 + B * Imax * S) * Imax^2 * (4/3), by positivity, ?_⟩
  intro D hDA hInv hjet hlin hupper z Z ε hε hεq s hg
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hscale (j : ℕ) : ‖Z j‖⁻¹ * s j ≤ S := by
    have hZ : 0 < ‖Z j‖ := norm_pos_iff.mpr (hg j).2.1
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hZ]
    exact (hg j).2.2.1
  refine physicalT3_nativeKineticDensity_tail_le_of_pointwiseResidual D z Z
    hB.le hI hS hε hεq hInv (fun j => (hg j).1) hscale ?_
  intro j w k
  let p := rgFourierProjection (D.shell.p w)
  let q := lastModeCenteredMomentum (k - p)
  have hq : ‖q‖ = dist k p := lastModeCenteredMomentum_norm_sub k p
  change ‖physicalT3NativeKineticResidual D (j+1) (z (j+1)) (Z j) w q‖ ≤ _
  change _ ≤ B * ‖z (j+1)‖ * ‖Z j‖⁻¹ * dist k p
  rw [← hq]
  by_cases hq₀ : q = 0
  · simp [hq₀, physicalT3NativeKineticResidual, linearDispersion]
  · by_cases ha : ‖q‖ ≤ Imax * s j
    · obtain ⟨hz, hZ, hsZ, hsmall, hradius⟩ := hg j
      exact (hJ D hDA hjet hlin hupper (j+1) (z (j+1)) (Z j) (hz.trans hεq)
        hZ hsZ hsmall w q 0 hq₀ (ha.trans_lt (hradius w)) ha).1
    · have hχ : nativeAdaptedInfraredCutoff D (j+1) q = 0 :=
        (lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) (j+1) q).2.2
          ((mul_le_mul_of_nonneg_right hInv (hs j)).trans_lt (lt_of_not_ge ha))
      simp [physicalT3NativeKineticResidual, hχ]
      positivity

end TiltedIsing.Impl.RG.Packet3
