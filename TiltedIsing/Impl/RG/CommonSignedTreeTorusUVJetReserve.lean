-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAbsorbedSymbol
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import Mathlib.Tactic

/-! # A uniform reserve for the two free UV determinants

The support of either integrated low-pass difference stays a fixed
fraction of the outer scale from the moving zero. The compensation is
quadratic in that scale on the support. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

private theorem nativeCutoff_bounds (O : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    0 ≤ nativeAdaptedInfraredCutoff O j q ∧ nativeAdaptedInfraredCutoff O j q ≤ 1 := by
  open TiltedIsing.Impl.Reference.GMT17NativeShell in
  unfold nativeAdaptedInfraredCutoff unitProfile theta
  exact ⟨mul_nonneg (cdf_range _).1 (cdf_range _).1,
    (mul_le_mul_of_nonneg_right (cdf_range _).2 (cdf_range _).1).trans
      (by simpa only [one_mul] using (cdf_range _).2)⟩

private theorem cutoffDifference_window (O : AdaptedInfraredCutoffData)
    (j : Fin 2) {q : ℝ × ℝ}
    (h : adaptedInfraredCutoff O 0 q ≠
      nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q) :
    O.shell.dStar.val / 4 ≤ momentumNorm (O.A q) ∧
      momentumNorm (O.A q) ≤ 2 * O.shell.dStar.val := by
  let s := O.shell.dStar.val
  let k : ℕ := if j = 0 then 0 else 1
  let t := infraredScale (movingNativeChart O).shell k
  have hs : 0 < s := O.shell.dStar.property
  have ht : 0 < t := div_pos (movingNativeScale O.shell.dStar).property (by positivity)
  have ht_eq : t = (s/2) / (2 : ℝ)^k := rfl
  have ht₁ : s/4 ≤ t := by
    rw [ht_eq]
    by_cases hj : j = 0 <;> simp [k, hj] <;> linarith
  have ht₂ : 2*t ≤ s := by
    rw [ht_eq]
    by_cases hj : j = 0 <;> simp [k, hj] <;> linarith
  have ho : momentumNorm (O.A ((infraredScale O.shell 0)⁻¹ • q)) =
      momentumNorm (O.A q) / s := by
    simp only [infraredScale, pow_zero, div_one, map_smul]
    exact (momentumNorm_scale _ _ (inv_pos.mpr hs)).trans (by dsimp [s]; ring)
  have hn : momentumNorm ((movingNativeChart O).A (t⁻¹ • q)) =
      momentumNorm (O.A q) / t := by
    change momentumNorm (O.A (t⁻¹ • q)) = _
    rw [map_smul]
    exact (momentumNorm_scale _ _ (inv_pos.mpr ht)).trans (by ring)
  constructor
  · by_contra! hq
    have H₀ : adaptedInfraredCutoff O 0 q = 1 :=
      O.shell.chi_one _ (ho ▸ (div_le_one hs).mpr (by linarith))
    have H₁ : nativeAdaptedInfraredCutoff (movingNativeChart O) k q = 1 :=
      (nativeAdaptedInfraredCutoff_spec _ _).2.1 q (hn ▸ (div_le_one ht).mpr (hq.le.trans ht₁))
    exact h (H₀.trans H₁.symm)
  · by_contra! hq
    have H₀ : adaptedInfraredCutoff O 0 q = 0 :=
      O.shell.chi_zero _ (ho ▸ (le_div_iff₀ hs).mpr hq.le)
    have H₁ : nativeAdaptedInfraredCutoff (movingNativeChart O) k q = 0 :=
      (nativeAdaptedInfraredCutoff_spec _ _).2.2 q (hn ▸ (le_div_iff₀ ht).mpr (by linarith))
    exact h (H₀.trans H₁.symm)

/-- All exact dressed zeros on the retained outer grid have equal
outer and native weights, for both relevant cutoffs. Thus no terminal
zero is used in the absorbed correction. -/
theorem physicalTorusUVCutoffs_eq_of_localZero
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w : Fin 2) (q : ℝ × ℝ)
    (hzero : localDispersion O.shell w q = 0) :
    adaptedInfraredCutoff O 0 q =
      nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q := by
  by_contra h
  obtain ⟨hlo, hhi⟩ := cutoffDifference_window O j h
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hlo
    have hp : 0 < O.shell.dStar.val / 4 := div_pos O.shell.dStar.property (by norm_num)
    exact (not_le_of_gt hp) (by simpa [momentumNorm] using hlo)
  have hqnorm : ‖q‖ ≤ 2 * O.shell.dStar.val * ‖O.A.symm.toContinuousLinearMap‖ := calc
    ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * (2 * O.shell.dStar.val) :=
      mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans hhi) (norm_nonneg _)
    _ = _ := mul_comm _ _
  have hrad := O.adapted_chart_margin.trans_le (by fin_cases w <;> simp :
    min (shellLocalRadius O.shell.toShellDispersionData 0)
      (shellLocalRadius O.shell.toShellDispersionData 1) ≤
        shellLocalRadius O.shell.toShellDispersionData w)
  have hball : q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius O.shell.toShellDispersionData w) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hqnorm.trans_lt hrad
  obtain ⟨_, hc, hlow⟩ := shellLocalRadius_spec O.shell.toShellDispersionData w
  exact (norm_pos_iff.mp ((mul_pos hc ((norm_pos_iff.mpr hq).trans_le
    (momentumProductNorm_le q))).trans_le (hlow q hball).1)) hzero

private theorem compensatingJet_norm_le (P : PhysicalDispersionSetup) (q : ℝ × ℝ)
    (B : ℝ) (hB : physicalChartParameterNorm P.y ≤ B) :
    ‖physicalDispersionJetPlus P q‖ ≤ (P.s0.val + 2 * ‖q‖) * B ∧
    ‖physicalDispersionJetMinus P q‖ ≤ (P.s0.val + 2 * ‖q‖) * B := by
  have h (u : ℂ) (hu : ‖u‖ ^ 2 ≤ ‖P.y.1‖ ^ 2 + ‖P.y.2.1‖ ^ 2 + ‖P.y.2.2‖ ^ 2) :
      ‖u‖ ≤ B := by
    apply le_trans _ hB
    unfold physicalChartParameterNorm
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hu
  have h₀ := h P.y.1 (by nlinarith [sq_nonneg ‖P.y.2.1‖, sq_nonneg ‖P.y.2.2‖])
  have h₁ := h P.y.2.1 (by nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.2‖])
  have h₂ := h P.y.2.2 (by nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.1‖])
  have hh (x : ℝ × ℝ) : ‖physicalDispersionJetPlus P x‖ ≤ (P.s0.val + 2 * ‖x‖) * B := by
    unfold physicalDispersionJetPlus
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.s0.property]
    have hBx := (norm_nonneg _).trans h₀
    have hs := P.s0.property.le
    have hx₁ : |x.1| ≤ ‖x‖ := Real.norm_eq_abs x.1 ▸ norm_fst_le x
    have hx₂ : |x.2| ≤ ‖x‖ := Real.norm_eq_abs x.2 ▸ norm_snd_le x
    calc
      _ ≤ P.s0.val * B + B * ‖x‖ + B * ‖x‖ := by gcongr
      _ = _ := by ring
  refine ⟨hh q, ?_⟩
  have hn : (-q.1, -q.2) = -q := rfl
  simpa only [physicalDispersionJetMinus, norm_star, hn, norm_neg] using hh (-q)

/-- Uniform in the grid and twist, both absorption factors stay within
one half of one. The cap depends only on the inverse chart bound and
a common second-derivative estimate. At a terminal zero the factor
equals one. The caller can choose the outer scale below the displayed
cap before making the compact chart selection. -/
theorem physicalTorusUVJetFactor_reserve_of_chartBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hs : O.shell.dStar = S.family.s₀)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (hparam : physicalChartParameterNorm (sourceFastSetup S.family S.member).y ≤ O.shell.dStar.val) :
    ∀ (j : Fin 2) (i : Fin G.modes), ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2 := by
  intro j i
  let s := O.shell.dStar.val
  let P := sourceFastSetup S.family S.member
  let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
  let χ := adaptedInfraredCutoff O 0 q
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q
  let a := witnessMovingCompensatingJet P k
  let D := localDispersion O.shell (G.grid i).1 q
  have hs₀ : 0 < s := O.shell.dStar.property
  change ‖1 + ((χ - ν : ℝ) : ℂ) / D * a - 1‖ ≤ 1/2
  rw [add_sub_cancel_left]
  by_cases he : χ = ν
  · simp [he]
  have hχne : χ ≠ 0 := by
    intro hχ₀
    have hν₀ : ν = 0 := by
      by_contra hν
      exact zero_ne_one (hχ₀.symm.trans (movingNativeChart_outer_plateau O _ q hν))
    exact he (hχ₀.trans hν₀.symm)
  have hχrange : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds _ _
  have hνrange : 0 ≤ ν ∧ ν ≤ 1 := nativeCutoff_bounds _ _ _
  obtain ⟨hlo, hhi⟩ := cutoffDifference_window O j he
  have hql : ‖q‖ ≤ 2 * I * s := calc
    ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ :=
      O.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ I * (2 * s) := by
      gcongr
      exact (momentumProductNorm_le _).trans hhi
    _ = _ := by ring
  have ht := infrared_quadratic_taylor_bound O.shell.D_gevreyTwo.1 E hE hderiv
    (O.shell.p (G.grid i).1) q
  rw [O.shell.zero, sub_zero, (O.shell.hasDifferential _).fderiv] at ht
  change ‖D - linearDispersion O.shell (G.grid i).1 q‖ ≤ E * ‖q‖ ^ 2 at ht
  have herror : E * ‖q‖ ^ 2 ≤ s / 8 := calc
    _ ≤ E * (2 * I * s)^2 := by gcongr
    _ = (E * (2*I)^2 * s) * s := by ring
    _ ≤ (1/8) * s := mul_le_mul_of_nonneg_right hcapD hs₀.le
    _ = _ := by ring
  have hD : s / 8 ≤ ‖D‖ := by
    have h := norm_sub_le D (D - linearDispersion O.shell (G.grid i).1 q)
    rw [sub_sub_cancel, adaptedLinearDispersion_norm] at h
    linarith [ht.trans herror]
  have hactive : 0 < adaptedInfraredCutoff O 0 q := lt_of_le_of_ne hχrange.1 hχne.symm
  have ha := S.compensatingJet_eq_activeFlavourJet_of_chart O (congrFun hp)
    (congrFun hχ) (G.grid i) hactive
  change a = (if (G.grid i).1 = 0 then physicalDispersionJetPlus P q
    else physicalDispersionJetMinus P q) at ha
  have hP : P.s0.val = s := congrArg Subtype.val hs.symm
  obtain ⟨hplus, hminus⟩ := compensatingJet_norm_le P q s hparam
  have hajet : ‖a‖ ≤ (s + 2 * ‖q‖) * s := by
    rw [ha]
    rw [hP] at hplus hminus
    split <;> assumption
  have hJ : ‖a‖ ≤ s / 16 := calc
    _ ≤ (s + 2 * ‖q‖) * s := hajet
    _ ≤ (s + 2 * (2 * I * s)) * s := by gcongr
    _ = ((1 + 4 * I) * s) * s := by ring
    _ ≤ (1/16) * s := mul_le_mul_of_nonneg_right hcapJ hs₀.le
    _ = _ := by ring
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div]
  apply (div_le_iff₀ ((by positivity : 0 < s / 8).trans_le hD)).2
  calc
    _ ≤ 1 * (s / 16) := by
      gcongr
      exact abs_le.mpr ⟨by linarith [hχrange.1, hνrange.2], by linarith [hχrange.2, hνrange.1]⟩
    _ = (1/2) * (s/8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by norm_num)

/-- In the same chart reserve every Gaussian determinant factor is
nonzero, on both the UV and the first-shell arrays. -/
theorem physicalTorusUVJetFactor_ne_zero_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (i : Fin G.modes)
    (h : ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2) :
    physicalTorusUVJetFactor G S O j i ≠ 0 := by
  intro hzero
  norm_num [hzero] at h

end TiltedIsing.Impl.RG.Packet3

