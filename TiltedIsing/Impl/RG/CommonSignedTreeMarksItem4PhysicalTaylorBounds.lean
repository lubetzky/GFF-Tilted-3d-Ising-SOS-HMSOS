-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalMultiplier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCurvature
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.JetKernelShellRealization
import Mathlib.Tactic

/-! # The denominator reserve on the actual Taylor shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The old-unit symbol on the packet member is uniformly bounded on the
small complex ratio history. The lower bound holds on the whole closed
physical annulus, so a nonzero cutoff always has a nonzero denominator. -/
theorem physicalItem4_oldMultiplier_bounds_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (z : ℕ → ℂ),
          (∀ l, ‖z l‖ ≤ 1 / 96) →
          ∀ k (w : Fin 2) (q : ℝ × ℝ),
            let A := movingNativeChart (P.O i y)
            let D := physicalNativeShellChart A
            let t := infraredScale D.shell k
            (q ∈ adaptedInfraredMomentumAnnulus D k →
              t / 4 ≤ ‖physicalItem4OldDenominator A k z w q‖) ∧
            ‖physicalItem4OldMultiplier A k z w q‖ ≤ 4 / t := by
  obtain ⟨I, _, S, _, _, E, _, hI, _, hS, _, _, hE, _, hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let H := 4 * E
  let L := H * (2 * I)^2
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min S (1 / (8 * L)), lt_min hS (by positivity), ?_⟩
  intro W s b P hs i y z hz k w q A D t
  have hO := hChart i.val (P.fast i) rfl (P.support_eq i).le (hs.trans (min_le_left _ _))
    y (P.O i y) (P.chart i y)
  have hAinv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := hO.1
  have hStar : D.shell.dStar.val = s.val / 2 := by
    have hsOuter : (P.O i y).shell.dStar = s := (P.chart i y).1
    change (P.O i y).shell.dStar.val / 2 = _
    rw [hsOuter]
  have hCap : D.shell.dStar.val ≤ 1 / (8 * L) := by
    rw [hStar]
    exact (show s.val / 2 ≤ s.val by linarith [s.property]).trans (hs.trans (min_le_right _ _))
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hJets (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D p‖ ≤ H := by
    change ‖iteratedFDeriv ℝ 2 (P.O i y).shell.D p‖ ≤ H
    have h := hO.2.2.1 0 p
    norm_num [H] at h ⊢
    linarith only [h]
  let Z := criticalComplexCumulativeNormalization z (k-1)
  obtain ⟨hZ, hGain⟩ :=
    criticalComplexShell_ratio_le_gain D z (by norm_num : 0 ≤ (1 / 96 : ℝ)) (by norm_num) hz k
  have hMu : ‖(t : ℂ) / Z‖ ≤ D.shell.dStar.val := by
    refine hGain.trans ?_
    simpa only [memory, Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] using
      item4Physical_curvatureGain_le D k k
  have hCut (j : ℕ) : 0 ≤ nativeAdaptedInfraredCutoff A j q ∧
      nativeAdaptedInfraredCutoff A j q ≤ 1 :=
    infraredCutoff_value_bounds D.shell (D.A ((infraredScale D.shell j)⁻¹ • q))
  have hDen (hq : q ∈ adaptedInfraredMomentumAnnulus D k) :
      t / 4 ≤ ‖physicalItem4OldDenominator A k z w q‖ := by
    let Ecurv := localDispersion D.shell w q - linearDispersion D.shell w q
    have hqNorm : ‖q‖ ≤ 2 * I * t := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ I * momentumNorm (D.A q) := mul_le_mul hAinv (momentumProductNorm_le _)
          (norm_nonneg _) hI.le
        _ ≤ I * (2 * t) := mul_le_mul_of_nonneg_left hq.2 hI.le
        _ = _ := by ring
    have hEcurv : ‖Ecurv‖ ≤ L * t^2 := by
      have h := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 H hH.le hJets
        (D.shell.p w) q
      rw [D.shell.zero, sub_zero, (D.shell.hasDifferential w).fderiv] at h
      calc
        ‖Ecurv‖ ≤ H * ‖q‖^2 := h
        _ ≤ H * (2 * I * t)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqNorm 2) hH.le
        _ = L * t^2 := by dsimp only [L]; ring
    have hDel : ‖Ecurv / Z‖ ≤ t / 8 := by
      have hCap' : L * D.shell.dStar.val ≤ 1 / 8 := by
        have h := (le_div_iff₀ (by positivity : 0 < 8 * L)).mp hCap
        nlinarith only [h]
      rw [norm_div]
      calc
        _ ≤ (L * t^2) / ‖Z‖ := div_le_div_of_nonneg_right hEcurv (norm_nonneg _)
        _ = t * (L * ‖(t : ℂ) / Z‖) := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
          ring
        _ ≤ t * (1 / 8) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hMu hL.le).trans hCap') ht.le
        _ = _ := by ring
    let u : ℂ := z k * (nativeAdaptedInfraredCutoff A k q : ℂ)
    have hu : ‖u‖ ≤ 1 / 4 := by
      rw [show ‖u‖ = ‖z k‖ * nativeAdaptedInfraredCutoff A k q by
        simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hCut k).1]]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hCut k).2).trans (hz k)).trans (by norm_num)
    have hu' : 3 / 4 ≤ ‖1 + u‖ := (by linarith : (3 / 4 : ℝ) ≤ 1 - ‖u‖).trans norm_one_add_ge
    have hp : 3 * t / 8 ≤ ‖(1 + u) * linearDispersion D.shell w q‖ := by
      rw [norm_mul, adaptedLinearDispersion_norm]
      exact (show 3 * t / 8 = (3 / 4) * (t / 2) by ring).trans_le
        (mul_le_mul hu' hq.1 (by positivity) (norm_nonneg _))
    change t / 4 ≤ ‖(1 + u) * linearDispersion D.shell w q + Ecurv / Z‖
    have h := norm_sub_le ((1 + u) * linearDispersion D.shell w q + Ecurv / Z) (Ecurv / Z)
    rw [add_sub_cancel_right] at h
    linarith only [h, hp, hDel]
  refine ⟨hDen, ?_⟩
  have hF : ‖(nativeAdaptedInfraredShell A k q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, nativeAdaptedInfraredShell]
    exact abs_le.mpr ⟨by linarith [(hCut k).1, (hCut (k+1)).2],
      by linarith [(hCut k).2, (hCut (k+1)).1]⟩
  by_cases hq : q ∈ adaptedInfraredMomentumAnnulus D k
  · have hPos := (div_pos ht (by norm_num : (0 : ℝ) < 4)).trans_le (hDen hq)
    rw [physicalItem4OldMultiplier, norm_div]
    calc
      _ ≤ 1 / (t / 4) := div_le_div_of_nonneg_right hF hPos.le |>.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (hDen hq))
      _ = 4 / t := by ring
  · have hcut : nativeAdaptedInfraredShell A k q = 0 := by
      by_contra hn
      exact hq (jetAdaptedShell_quotient_G3 D k (fun _ => 1) (by
        change (nativeAdaptedInfraredShell A k q : ℂ) / 1 ≠ 0
        simpa only [div_one] using Complex.ofReal_ne_zero.mpr hn))
    simp only [physicalItem4OldMultiplier, hcut, Complex.ofReal_zero, zero_div, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Packet3
