-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Shell
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Uniform curvature control on the outgoing low-pass support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ContDiff

/-- The moving member's common Hessian and inverse-chart control give
the required bound even arbitrarily close to a Fermi center. Neither
the proof nor the bound divides by an eigenvalue at that center. -/
theorem physicalT2_remainingCurvature_of_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap → ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
        (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ 1/4) →
        ∀ j (w : Fin 2) (q : ℝ × ℝ),
          let A := movingNativeChart (P.O i y)
          let Z := criticalComplexCumulativeNormalization z j
          let L := linearDispersion A.shell w q
          let E := localDispersion A.shell w q - L
          nativeAdaptedInfraredCutoff A (j+1) q ≠ 0 → ‖E/Z‖ ≤ ‖L‖ / 4
    := by
  obtain ⟨I,_,S,_,_,E,_,hI,_,hS,_,_,hE,_,hjets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let cap := min S (1/(32*E*I^2))
  refine ⟨cap,lt_min hS (by positivity),?_⟩
  intro W s b P hs i y z hz j w q A Z L R hχ
  let O := P.O i y
  have hO := P.chart i y
  have hout : O.shell.dStar.val = s.val := congrArg Subtype.val hO.1
  obtain ⟨hInv,_,hDeriv,_⟩ := hjets i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y O hO
  have hDiff : ContDiff ℝ ∞ A.shell.D := A.shell.D_gevreyTwo.1
  have hess (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 A.shell.D p‖ ≤ 4*E := by
    change ‖iteratedFDeriv ℝ 2 O.shell.D p‖ ≤ 4*E
    have h := hDeriv 0 p
    norm_num [Nat.factorial] at h
    linarith only [h]
  have hR : ‖R‖ ≤ (4*E)*‖q‖^2 := by
    have h := infrared_quadratic_taylor_bound hDiff (4*E) (by positivity) hess (A.shell.p w) q
    rw [A.shell.zero w, sub_zero, (A.shell.hasDifferential w).fderiv] at h
    exact h
  have hq : ‖q‖ ≤ I * ‖L‖ := by
    have hh := A.A.symm.toContinuousLinearMap.le_opNorm (A.A q)
    change ‖A.A.symm (A.A q)‖ ≤ ‖A.A.symm.toContinuousLinearMap‖ * ‖A.A q‖ at hh
    rw [A.A.symm_apply_apply] at hh
    have hInv' : ‖A.A.symm.toContinuousLinearMap‖ ≤ I := hInv
    change ‖q‖ ≤ I * ‖linearDispersion A.shell w q‖
    rw [adaptedLinearDispersion_norm]
    exact hh.trans (mul_le_mul hInv' (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  let t := infraredScale A.shell (j+1)
  have ht : 0 < t := div_pos A.shell.dStar.property (by positivity)
  have hL : ‖L‖ ≤ 2*t := by
    have h := lt_of_not_ge fun he => hχ ((nativeAdaptedInfraredCutoff_spec A (j+1)).2.2 q he)
    change momentumNorm (A.A (t⁻¹ • q)) < 2 at h
    rw [map_smul, referenceLattice_momentumNorm_smul (inv_pos.mpr ht), inv_mul_eq_div] at h
    change ‖linearDispersion A.shell w q‖ ≤ 2*t
    rw [adaptedLinearDispersion_norm]
    exact ((div_lt_iff₀ ht).mp h).le
  obtain ⟨hZ,hRatio⟩ := criticalComplexShell_ratio_le_gain A z
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) hz (j+1)
  change 0 < ‖Z‖ at hZ
  change ‖(t : ℂ)/Z‖ ≤ _ at hRatio
  have hg : runningCurvatureGain A.shell 0 (1/4) (j+1) ≤ infraredScale A.shell 0 := by
    unfold runningCurvatureGain
    rw [← runningCurvatureRatio_eq_rpow (by norm_num : (1/4 : ℝ) < 1)]
    apply runningCurvatureRatio_le_initial (by norm_num)
    exact (div_pos A.shell.dStar.property (by positivity)).le
  have htZ : t / ‖Z‖ ≤ s.val := by
    have h := hRatio.trans hg
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
    have hsn : infraredScale A.shell 0 = s.val / 2 := by
      change O.shell.dStar.val/2 / (2:ℝ)^0 = s.val/2
      rw [hout,pow_zero,div_one]
    rw [hsn] at h
    linarith [s.property]
  have hCap : 32*E*I^2*s.val ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*E*I^2)).mp (hs.trans (min_le_right _ _))
    linarith only [h]
  rw [norm_div]
  calc
    _ ≤ ((4*E)*(I*‖L‖)^2)/‖Z‖ := by
      apply div_le_div_of_nonneg_right _ hZ.le
      exact hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) (by positivity))
    _ = 4*E*I^2*(‖L‖/‖Z‖)*‖L‖ := by ring
    _ ≤ 4*E*I^2*((2*t)/‖Z‖)*‖L‖ := by
      gcongr
    _ = (8*E*I^2)*(t/‖Z‖)*‖L‖ := by ring
    _ ≤ (8*E*I^2)*s.val*‖L‖ := by gcongr
    _ ≤ ‖L‖/4 := by
      have hh := mul_le_mul_of_nonneg_right (show 8*E*I^2*s.val ≤ 1/4 by linarith) (norm_nonneg L)
      linarith

end TiltedIsing.Impl.RG.Packet3
