-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellDenominator
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import Mathlib.Tactic

/-! # Native old-unit ratio variations in the displaced Fourier norms -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped ContDiff

/-- The cutoff divided by the incoming field denominator in old units. -/
noncomputable def chartRatioFactor (j : ℕ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  let χ : ℂ := cutoffLift j (-chartCellMomentum q)
  χ * (1 + z * χ)⁻¹

/-- The normalized ratio secant of the folded shell, with one additional
resolvent factor when used for the quadratic remainder. -/
noncomputable def chartRatioProductMultiplier (j : ℕ) (z ξ : ℂ) (u : Option ℂ)
    (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  chartOldUnitMultiplier j z w q *
    (chartRatioFactor j ξ q * u.elim 1 (fun v => chartRatioFactor j v q))

/-- The native ratio variation paired with the same jet labels and Fourier
phases as the original old-unit line. -/
noncomputable def chartRatioProductPairing (j : ℕ) (z ξ : ℂ) (u : Option ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  jetKernelOneStepShellPairingData chartCellFermi
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1
      (chartRatioProductMultiplier j z ξ u w)))

theorem chartRatioFactor_norm_le (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (q : ℝ × ℝ) :
    ‖chartRatioFactor j z q‖ ≤ 2 := by
  let χ : ℂ := cutoffLift j (-chartCellMomentum q)
  have hχ : ‖χ‖ ≤ 1 := by
    rw [show χ = (cutoffLift j (-chartCellMomentum q) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffLift_range _ _).1]
    exact (cutoffLift_range _ _).2
  have hd : 1 / 2 ≤ ‖1 + z * χ‖ := chartDressing_norm_lower hz j (-chartCellMomentum q)
  change ‖χ * (1 + z * χ)⁻¹‖ ≤ 2
  rw [← div_eq_mul_inv, norm_div]
  exact (div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd)).mpr (by linarith)

private noncomputable def chartRescaledRatioFactor (D : InfraredShellData) (z : ℂ)
    (q : ℝ × ℝ) : ℂ :=
  chartRescaledProfile D q * (1 + z * chartRescaledProfile D q)⁻¹

private theorem chartRescaledRatioFactor_eq (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (z : ℂ) (q : ℝ × ℝ) :
    chartRescaledRatioFactor D z q = chartRatioFactor j z (infraredScale D j • q) := by
  rw [chartRescaledRatioFactor, chartRatioFactor, chartRescaledProfile_eq D hj,
    chartRescaledPhysicalMap_scale]

private theorem chartRescaledRatioFactor_contDiff (D : InfraredShellData)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ContDiff ℝ ∞ (chartRescaledRatioFactor D z) := by
  have hχ := (chartRescaledProfile_gevrey D).1
  refine hχ.mul ((contDiff_const.add (contDiff_const.mul hχ)).inv fun q => ?_)
  have hn := chartDressing_norm_lower hz 1
    (GMT17NativeShell.radius 1 • chartRescaledPhysicalMap D q)
  rw [← chartRescaledProfile_eq D (show 1 ≤ 1 by rfl) q] at hn
  exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hn)

theorem chartRatioFactor_contDiff (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ContDiff ℝ ∞ (chartRatioFactor j z) := by
  let s := infraredScale D j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have he : chartRatioFactor j z = fun q => chartRescaledRatioFactor D z (s⁻¹ • q) := by
    funext q
    rw [chartRescaledRatioFactor_eq D hj, show infraredScale D j = s from rfl,
      smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [he]
  exact (chartRescaledRatioFactor_contDiff D hz).comp (contDiff_id.const_smul _)

theorem chartRatioProductMultiplier_contDiff (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    {z ξ : ℂ} {u : Option ℂ} (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2)
    (hu : ∀ v ∈ u, ‖v‖ ≤ 1 / 2) (w : Fin 2) :
    ContDiff ℝ ∞ (chartRatioProductMultiplier j z ξ u w) := by
  refine (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w).mul
    ((chartRatioFactor_contDiff D hj hξ).mul ?_)
  cases u with
  | none => exact contDiff_const
  | some v => exact chartRatioFactor_contDiff D hj (hu v (by simp))

theorem chartRatioProductMultiplier_hasCompactSupport (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z ξ : ℂ) (u : Option ℂ) (w : Fin 2) :
    HasCompactSupport (chartRatioProductMultiplier j z ξ u w) :=
  (chartOldUnitMultiplier_hasCompactSupport D hj z w).mul_right

private theorem chartRescaledRatioFactor_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧ ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ∀ q i k,
      ‖shellMultiPartial (chartRescaledRatioFactor D z) (i, k) q‖ ≤
        A * B ^ (i + k) * ((i + k).factorial : ℝ) ^ 2 := by
  obtain ⟨hχ, A, B, hA, hB, hχjet⟩ := chartRescaledProfile_gevrey D
  obtain ⟨R, hR, hInv⟩ := chartRescaledDressing_inverse_jets D
  let T := max 1 (max B R)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 (A * 2), 2 * T, le_max_left _ _, by positivity, ?_⟩
  intro z hz q i k
  have hDen : ContDiff ℝ ∞ (fun q => (1 + z * chartRescaledProfile D q)⁻¹) := by
    refine (contDiff_const.add (contDiff_const.mul hχ)).inv fun q => ?_
    have hn := chartDressing_norm_lower hz 1
      (GMT17NativeShell.radius 1 • chartRescaledPhysicalMap D q)
    rw [← chartRescaledProfile_eq D (show 1 ≤ 1 by rfl) q] at hn
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hn)
  refine (shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hχ.contDiffOn hDen.contDiffOn
    q (Set.mem_univ _) A 2 T hA.le (by norm_num) hT.le ?_ ?_ i k).trans ?_
  · intro a b
    refine ((shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχ.contDiffOn q
      (Set.mem_univ _) a b).trans (hχjet _ q)).trans ?_
    gcongr
    exact (le_max_left B R).trans (le_max_right _ _)
  · intro a b
    refine (hInv hz q a b).trans ?_
    gcongr
    exact (le_max_right B R).trans (le_max_right _ _)
  · gcongr
    exact le_max_right _ _

noncomputable def chartRatioMarkedMultiplier (s : ℝ) (a b : Option (Fin 2))
    (j : ℕ) (z ξ : ℂ) (u : Option ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  chartRatioProductMultiplier j z ξ u w q *
    (((chartSineMarkScale s a : ℂ)⁻¹ * chartSineMark a q) *
      ((chartSineMarkScale s b : ℂ)⁻¹ * chartSineMark b q))

private theorem chartRatioMarkedMultiplier_eq (s : ℝ) (a b : Option (Fin 2))
    (j : ℕ) (z ξ : ℂ) (u : Option ℂ) (w : Fin 2) (q : ℝ × ℝ) :
    chartRatioMarkedMultiplier s a b j z ξ u w q =
      chartNormalizedMarkedMultiplier s a b j z w q *
        (chartRatioFactor j ξ q * u.elim 1 (fun v => chartRatioFactor j v q)) := by
  unfold chartRatioMarkedMultiplier chartRatioProductMultiplier chartNormalizedMarkedMultiplier
  ring

private theorem chartRatioMarkedMultiplier_contDiff (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) {z ξ : ℂ} {u : Option ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) (hu : ∀ v ∈ u, ‖v‖ ≤ 1 / 2)
    (s : ℝ) (a b : Option (Fin 2)) (w : Fin 2) :
    ContDiff ℝ ∞ (chartRatioMarkedMultiplier s a b j z ξ u w) :=
  (chartRatioProductMultiplier_contDiff D hj hz hξ hu w).mul
    ((contDiff_const.mul (chartSineMark_contDiff a)).mul
      (contDiff_const.mul (chartSineMark_contDiff b)))

private theorem chartRatioMarkedMultiplier_rescaled (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (z ξ : ℂ) (u : Option ℂ) (a b : Option (Fin 2)) (w : Fin 2) :
    let s := infraredScale D j
    shellRescaledMultiplier (chartRatioMarkedMultiplier s a b j z ξ u w) s = fun q =>
      shellRescaledMultiplier (chartNormalizedMarkedMultiplier s a b j z w) s q *
        (chartRescaledRatioFactor D ξ q * u.elim 1 (fun v => chartRescaledRatioFactor D v q)) := by
  intro s
  funext q
  unfold shellRescaledMultiplier
  rw [chartRatioMarkedMultiplier_eq, chartRescaledRatioFactor_eq D hj, mul_assoc]
  cases u with
  | none => rfl
  | some v => rw [Option.elim_some, Option.elim_some, chartRescaledRatioFactor_eq D hj]

private theorem chartRatioMarkedMultiplier_rescaled_jets (D : InfraredShellData) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {z ξ : ℂ} {u : Option ℂ},
      ‖z‖ ≤ 1 / 2 → ‖ξ‖ ≤ 1 / 2 → (∀ v ∈ u, ‖v‖ ≤ 1 / 2) →
      ∀ w a b, let s := infraredScale D j
        ShellRescaledGevreyJets (chartRatioMarkedMultiplier s a b j z ξ u w) s C B := by
  obtain ⟨A, B, hA, hB, hbase⟩ := chartNormalizedMarkedMultiplier_rescaled_jets D
  obtain ⟨C, R, hC, hR, hfactor⟩ := chartRescaledRatioFactor_jets D
  let T := max B R
  have hT : 0 < T := hB.trans_le (le_max_left _ _)
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨A * (C * C), 4 * T, by positivity, by positivity, ?_⟩
  intro j hj z ξ u hz hξ hu w a b s q i k
  let F := shellRescaledMultiplier (chartNormalizedMarkedMultiplier s a b j z w) s
  let P := chartRescaledRatioFactor D ξ
  let Q (q : ℝ × ℝ) := u.elim 1 (fun v => chartRescaledRatioFactor D v q)
  have hF := shellRescaledMultiplier_contDiff
    (chartMarkedMultiplier_contDiff (j := j) (hz.trans_lt (by norm_num)) s a b w) s
  have hP := chartRescaledRatioFactor_contDiff D hξ
  have hQ : ContDiff ℝ ∞ Q := by
    cases u with
    | none => exact contDiff_const
    | some v => exact chartRescaledRatioFactor_contDiff D (hu v (by simp))
  have hQjet (a b : ℕ) :
      ‖shellMultiPartial Q (a, b) q‖ ≤ C * T ^ (a + b) * ((a + b).factorial : ℝ) ^ 2 := by
    cases u with
    | none =>
      change ‖shellMultiPartial (fun _ => (1 : ℂ)) (a, b) q‖ ≤ _
      by_cases h : a + b = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a b
        have he : shellMultiPartial (fun _ : ℝ × ℝ => (1 : ℂ)) (0, 0) q = 1 := rfl
        simpa only [he, norm_one, Nat.add_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, one_pow, mul_one] using hC
      · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, norm_zero]
        positivity
    | some v =>
      refine (hfactor (hu v (by simp)) q a b).trans ?_
      gcongr
      exact le_max_right _ _
  have hPQ := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hP.contDiffOn hQ.contDiffOn
    q (Set.mem_univ _) C C T hCp.le hCp.le hT.le
      (fun a b => (hfactor hξ q a b).trans (by gcongr; exact le_max_right _ _)) hQjet
  rw [chartRatioMarkedMultiplier_rescaled D hj]
  change ‖shellMultiPartial (fun q => F q * (P q * Q q)) (i, k) q‖ ≤ _
  refine (shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hF.contDiffOn
    (hP.mul hQ).contDiffOn q (Set.mem_univ _) A (C * C) (2 * T)
    hA.le (by positivity) (by positivity) ?_ hPQ i k).trans_eq (by ring)
  intro a' b'
  refine (hbase hj hz w a b q a' b').trans ?_
  gcongr
  linarith only [le_max_left B R, hT]

/-- Weighted sums of all normalized marked Fourier lines, with constants
fixed before the depth, incoming ratio and derivative labels. -/
theorem chartRatioMarkedMultiplier_weighted_lines (D : InfraredShellData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {j : ℕ}, 1 ≤ j → ∀ {z ξ : ℂ} {u : Option ℂ},
      ‖z‖ ≤ 1 / 2 → ‖ξ‖ ≤ 1 / 2 → (∀ v ∈ u, ‖v‖ ≤ 1 / 2) →
      ∀ w a b (l m : JetMultiIndex),
        let s := infraredScale D j
        let F (x : Position) := ‖jetShellMultiplierJets (fun v => jetShellInverseDensity 1
          (chartRatioMarkedMultiplier s a b j z ξ u v)) l m w x‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        Summable F ∧ (∑' x, F x) ≤ C * s ^ (l.order + m.order) / s := by
  obtain ⟨A, B, hA, hB, hjets⟩ := chartRatioMarkedMultiplier_rescaled_jets D
  obtain ⟨C, c, hC, hc, hdec⟩ := coefficientRgShellMultiplier_spatial_of_rescaledSupport
    (chartInnerLineRadius D) D.dStar.val A B (chartInnerLineRadius_pos D) D.dStar.property hA hB
  let T := Real.sqrt (Real.sqrt 2)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨C, c / (2 * T), hC, by positivity, ?_⟩
  intro κ hκ hcap j hj z ξ u hz hξ hu w a b l m s F
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  let G := chartRatioMarkedMultiplier s a b j z ξ u
  have hg := chartRatioMarkedMultiplier_contDiff D hj hz hξ hu s a b w
  have hsup : Function.support (shellRescaledMultiplier (G w) s) ⊆
      Metric.closedBall 0 (chartInnerLineRadius D) := by
    intro q hq
    apply chartNormalizedMarkedMultiplier_rescaled_support D hj z w a b
    change shellRescaledMultiplier (chartRatioMarkedMultiplier s a b j z ξ u w) s q ≠ 0 at hq
    rw [chartRatioMarkedMultiplier_rescaled D hj] at hq
    exact left_ne_zero_of_mul hq
  have hGc : HasCompactSupport (G w) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) (s * chartInnerLineRadius D)) ?_
    intro p hp
    have he : s • (s⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have h := hsup (show s⁻¹ • p ∈
        Function.support (shellRescaledMultiplier (G w) s) from by
      unfold Function.support shellRescaledMultiplier
      rw [Set.mem_ofPred_eq, he]
      exact mul_ne_zero (by exact_mod_cast hs.ne') hp)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul, div_le_iff₀ hs] at h
    simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm s] using h
  let d := l.val 0 + m.val 0
  let e := l.val 1 + m.val 1
  have hd : d + e = l.order + m.order := by
    simp [d, e, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hdeg : d + e ≤ 4 := hd ▸ Nat.add_le_add l.property m.property
  obtain ⟨hS, hB⟩ := hdec s hs (infraredScale_le_dStar D j) (G w) hg hGc hsup
    (hjets hj hz hξ hu w a b) d e hdeg
  let H (x : Position) := Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) *
    ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (d, e) (x.1, x.2)‖
  have hpoint (x : Position) : F x ≤ H x := by
    dsimp only [F, H]
    rw [jetShellMultiplierJets_eq_multiPartial G 1 w hg hGc]
    simp only [one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    rw [mul_comm (Real.exp _) _]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    have hrate : κ * T ≤ c / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * T)).mp hcap
      linarith
    apply mul_le_mul hrate (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le
  have hFs : Summable F := hS.of_nonneg_of_le (fun x =>
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hpoint
  refine ⟨hFs, (hFs.tsum_le_tsum hpoint hS).trans ?_⟩
  rw [← hd]
  exact hB

end TiltedIsing.Impl.Reference.GMT17Native
