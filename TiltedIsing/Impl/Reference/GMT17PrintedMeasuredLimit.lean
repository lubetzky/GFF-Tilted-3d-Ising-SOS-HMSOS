-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalFromFixedRatio
import Mathlib.Tactic

/-! # The limit on the measured printed trajectory -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51 Filter
open scoped Topology

private theorem measuredV2_tendsto_of_beta_error (w B : ℕ → ℝ) (L K : ℝ)
    (hw : Tendsto w atTop (𝓝 L))
    (hB : ∀ j, |B j - (w (j + 1) - w j) / 4| ≤ K * (2 : ℝ) ^ (-(j : ℝ) / 2)) :
    Tendsto B atTop (𝓝 0) := by
  let b (j : ℕ) := (w (j + 1) - w j) / 4
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, Function.comp_apply, sub_self, zero_div] using
      ((hw.comp (tendsto_add_atTop_nat 1)).sub hw).div_const 4
  have ht : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hP : Tendsto (fun j : ℕ => K * (2 : ℝ) ^ (-(j : ℝ) / 2)) atTop (𝓝 0) := by
    have he (j : ℕ) : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    simpa only [he, mul_zero] using ht.const_mul K
  have hErr : Tendsto (fun j => B j - b j) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun _ => abs_nonneg _) hB
  simpa only [sub_add_cancel, zero_add] using hErr.add hb

/-- Under the GMT17 Proposition 10 input, on one interval before the physical
member and its resize, the canonical normalized beta tends to zero
along the measured history in the units of Lemma 5.23 [`lem:reference-localization-comparison`]. The same
printed witness supplies all the finite prefixes. -/
theorem printedMeasuredTaylorBetaV2_tendsto_zero_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) (h10 : GMT17Proposition10Input) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧ ∀ (a : ℝ), |a| < r →
      ∃ w : ℕ → ℝ, Functional.HasPrintedTrajectory a w ∧
        ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b), s.val ≤ S →
          ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
            let B := physicalNativeShellChart (movingNativeChart (P.O i y))
            ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val),
              let D := criticalResizeCutoff B cut hcut
              let Δ := |D.A.toLinearEquiv.toLinearMap.det|
              let t (k : ℕ) := Δ * (w k / 4)
              Tendsto (fun j => normalizedPureReferenceBeta D t j / Δ) atTop (𝓝 0) := by
  obtain ⟨S, r, _, C, hS, hr, _, _, H⟩ := printedCausalPhysicalComparisonV2_of_printedPrefix E support hsupport
  obtain ⟨R, K, θ, F, w, hR, hK, hθ, _, _, H10⟩ := h10
  let e := r / 2
  have he : 0 < e := half_pos hr
  have her : e ≤ r := (half_lt_self hr).le
  have hCont : ContinuousAt bareCoordinate 0 := by unfold bareCoordinate; fun_prop
  have hbareZero : bareCoordinate 0 = 0 := by simp [bareCoordinate]
  obtain ⟨d, hd, hB⟩ := Metric.continuousAt_iff.mp hCont (2 * e) (by positivity)
  let r₁ := min R (min d (min 1 (e / (1 + K))))
  have hr₁ : 0 < r₁ := lt_min hR (lt_min hd (lt_min zero_lt_one (by positivity)))
  refine ⟨S, r₁, hS, hr₁, ?_⟩
  intro a ha
  obtain ⟨hTraj, hw0, hlim, hErr⟩ := H10 a (ha.trans_le (min_le_left _ _))
  have hd' : |a| < d := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbare : |w a 0| ≤ 2 * e := by
    have h := hB (x := a) (by simpa only [Real.dist_eq, sub_zero] using hd')
    rw [show w a 0 = bareCoordinate a from hw0, ← sub_zero (bareCoordinate a), ← hbareZero, ← Real.dist_eq]
    exact h.le
  have ha₁ : |a| ≤ 1 := ha.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha₂ : |a| ≤ e / (1 + K) :=
    ha.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hKa : K * a^2 ≤ e := by
    have h := (le_div_iff₀ (show 0 < 1 + K by positivity)).mp ha₂
    have h2 : |a| * |a| ≤ |a| := (mul_le_mul_of_nonneg_left ha₁ (abs_nonneg a)).trans_eq (mul_one _)
    rw [abs_mul_abs_self] at h2
    nlinarith only [h, mul_le_mul_of_nonneg_left h2 hK.le, abs_nonneg a]
  have hNorm (k : ℕ) : |w a k - F a| ≤ e := by
    have hpow : (2 : ℝ) ^ (-θ * (k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (Nat.cast_nonneg _))
    exact (hErr k).trans (((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (mul_one _)).trans hKa)
  let u (k : ℕ) := w a k / 4
  have hu (k : ℕ) : |u k| ≤ e := by
    have h₀ : |F a - w a 0| ≤ e := by rw [abs_sub_comm]; exact hNorm 0
    have h := (abs_sub_le (w a k) (F a) (w a 0)).trans (add_le_add (hNorm k) h₀)
    have h' := (abs_sub_le (w a k) (w a 0) 0).trans (add_le_add h (by simpa only [sub_zero] using hbare))
    rw [sub_zero] at h'
    change |w a k / 4| ≤ e
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith only [h']
  have hU0 : bareCoordinate a = 4 * u 0 := by rw [show bareCoordinate a = w a 0 from hw0.symm]; unfold u; ring
  obtain ⟨V, ell, z, hPrefix, hNormRead⟩ := hTraj.exists_prescribedPrefixesV2
  refine ⟨w a, hTraj, ?_⟩
  intro W s b P hs i y B cut hcut D Δ t
  refine measuredV2_tendsto_of_beta_error (w a) _ (F a) (C * e^2) hlim ?_
  intro j
  have h := (H W s b P hs i y cut hcut e he her j u a hU0 (fun k _ => hu k) V ell z (hPrefix j)).2 j le_rfl
  have hval : (ell (j + 1) / (1 + z (j + 1))^2 - 4 * u j) / 4 = (w a (j + 1) - w a j) / 4 := by
    rw [← hNormRead (j + 1)]
    unfold u
    ring
  rw [hval] at h
  exact h.2

end TiltedIsing.Impl.Reference.GMT17Printed
