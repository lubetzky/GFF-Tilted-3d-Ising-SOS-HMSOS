-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetGrid
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetGrid
import Mathlib.Tactic

/-! # The ultraviolet jet pressure costs the area of the cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers MeasureTheory Metric Set Transfer Weak51

/-- Both ultraviolet compensation logarithms are supported in disks of
radius at most twice the outer scale times the inverse chart norm. The
half-disc bound and the disk areas make this part of the pressure
arbitrarily small by choosing the cutoff before temperature
(the proof of Theorem 5.39 [`thm:canonical-local-limit`], ultraviolet contribution to the vacuum density). -/
theorem physicalT3_nativeUVJetDensity_le_of_chartBounds
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (hs : P.s0 = O.shell.dStar)
    (I M : ℝ) (hI : 0 < I) (hM : 0 ≤ M)
    (hInv : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hHess : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ M)
    (hcapD : M * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (hy : physicalChartParameterNorm P.y ≤ O.shell.dStar.val) :
    ‖physicalT3NativeUVJetDensity O P‖ ≤
      (((2 * Real.pi)^2)⁻¹ : ℝ) * (2 * (4 * I * O.shell.dStar.val)^2) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let R := 2 * I * O.shell.dStar.val
  have hR : 0 ≤ R := by dsimp only [R]; positivity [O.shell.dStar.property]
  have hsmall := physicalT3_nativeUVJetCorrection_le_of_chartBounds O P hs I M hI hM
    hInv hHess hcapD hcapJ hy
  let center (w : Fin 2) := rgFourierProjection (O.shell.p w)
  let f (w : Fin 2) (k : FourierTorus) := Complex.log (1 +
    physicalT3NativeUVJetCorrection O P w (lastModeCenteredMomentum (k - center w)))
  have hsingle (w : Fin 2) : ‖∫ k, f w k‖ ≤ (2 * R)^2 := by
    have hzero (k : FourierTorus) (hk : k ∉ closedBall (center w) R) : f w k = 0 := by
      have hdist : R < dist k (center w) := lt_of_not_ge fun he => hk (mem_closedBall.mpr he)
      have hle : 2 * ‖O.A.symm.toContinuousLinearMap‖ * O.shell.dStar.val ≤ R := by
        dsimp only [R]
        gcongr
        exact O.shell.dStar.property.le
      have hq := hle.trans_lt hdist
      rw [← lastModeCenteredMomentum_norm_sub] at hq
      simp only [f, nativeUVJetCorrection_zero_of_outside O P w _ hq, add_zero, Complex.log_one]
    have hval (k : FourierTorus) : ‖f w k‖ ≤ 1 := by
      let q := lastModeCenteredMomentum (k - center w)
      calc
        _ ≤ (3/2 : ℝ) * ‖physicalT3NativeUVJetCorrection O P w q‖ :=
          Complex.norm_log_one_add_half_le_self (hsmall w q)
        _ ≤ (3/2 : ℝ) * (1/2) := mul_le_mul_of_nonneg_left (hsmall w q) (by norm_num)
        _ ≤ 1 := by norm_num
    have hvol : volume.real (closedBall (center w) R) = (min (2 * Real.pi) (2 * R))^2 := by
      rw [← closedBall_prod_same, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
        AddCircle.volume_closedBall, AddCircle.volume_closedBall, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), ← pow_two]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    calc
      _ ≤ 1 * volume.real (closedBall (center w) R) :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun k _ => hval k)
      _ ≤ (2 * R)^2 := by
        rw [one_mul, hvol]
        exact pow_le_pow_left₀ (le_min Real.two_pi_pos.le (by positivity)) (min_le_right _ _) 2
  change ‖((((2 * Real.pi)^2)⁻¹ : ℝ) : ℂ) * ∑ w : Fin 2, ∫ k, f w k‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => hsingle w).trans_eq ?_)
  rw [Fin.sum_univ_two]
  dsimp only [R]
  ring

end TiltedIsing.Impl.RG.Packet3
