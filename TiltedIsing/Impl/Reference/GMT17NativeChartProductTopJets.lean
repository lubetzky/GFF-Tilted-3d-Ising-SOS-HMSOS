-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellDenominator
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import all TiltedIsing.Impl.Reference.GMT17NativeShellLine
import Mathlib.Tactic

/-! # Gevrey estimates on the folded GMT17 product top -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG
open scoped ContDiff Topology

private noncomputable def chartProductTopRadius (D : InfraredShellData) : ℝ :=
  max 1 (4 * Real.pi / (3 * D.dStar.val))

private theorem chartProductTopRadius_pos (D : InfraredShellData) :
    0 < chartProductTopRadius D := zero_lt_one.trans_le (le_max_left _ _)

private theorem chartProductTop_shell_support (D : InfraredShellData) (q : ℝ × ℝ)
    (h : shellLift 0 (chartRescaledPhysicalMap D q) ≠ 0) :
    |(chartRescaledPhysicalMap D q).1| ≤ 2 * Real.pi / 3 ∧
      |(chartRescaledPhysicalMap D q).2| ≤ 2 * Real.pi / 3 ∧
      Real.pi / 6 ≤ momentumNorm (chartRescaledPhysicalMap D q) := by
  let p := chartRescaledPhysicalMap D q
  have haxis : ¬ (2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2|) := by
    intro he
    exact h (by rw [shellLift, cutoffLift_zero_of_axis 0 he, cutoffLift_zero_of_axis 1 he, sub_self])
  push Not at haxis
  refine ⟨haxis.1.le, haxis.2.le, ?_⟩
  by_contra! hp
  have h₀ : (2 : ℝ) ^ (0 : ℕ) * momentumNorm p ≤ Real.pi / 3 := by
    simp only [pow_zero, one_mul]
    linarith [Real.pi_pos]
  have h₁ : (2 : ℝ) ^ (1 : ℕ) * momentumNorm p ≤ Real.pi / 3 := by
    simp only [pow_one]
    linarith
  exact h (by rw [shellLift, cutoffLift_one_of_norm_le 0 h₀, cutoffLift_one_of_norm_le 1 h₁, sub_self])

private theorem chartProductTop_denominator_lower (D : InfraredShellData) (q : ℝ × ℝ)
    (w : Fin 2) (h : shellLift 0 (chartRescaledPhysicalMap D q) ≠ 0) :
    Real.pi / 48 ≤ ‖chartNormalizedSineDenominator D 0 w q‖ := by
  let p := chartRescaledPhysicalMap D q
  obtain ⟨h₁, h₂, hr⟩ := chartProductTop_shell_support D q h
  have hπ : 2 * Real.pi / 3 ≤ 9 / 4 := by linarith [Real.pi_lt_d2]
  have hs₁ := (sq_le_sq₀ (by positivity : 0 ≤ |p.1| / 8) (abs_nonneg (Real.sin p.1))).mpr
    (sine_lower (h₁.trans hπ))
  have hs₂ := (sq_le_sq₀ (by positivity : 0 ≤ |p.2| / 8) (abs_nonneg (Real.sin p.2))).mpr
    (sine_lower (h₂.trans hπ))
  rw [div_pow, sq_abs, sq_abs] at hs₁ hs₂
  have hs : momentumNorm p / 8 ≤ momentumNorm (sineMomentum p) := by
    apply (sq_le_sq₀ (div_nonneg (momentumNorm_nonneg p) (by norm_num)) (momentumNorm_nonneg _)).mp
    rw [div_pow, momentum_sq, momentum_sq]
    change (p.1 ^ 2 + p.2 ^ 2) / (8 : ℝ) ^ 2 ≤ Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2
    linarith
  rw [chartNormalizedSineDenominator]
  simp only [radius, pow_zero, inv_one, Complex.ofReal_one, one_smul, one_mul, dirac_norm]
  change Real.pi / 48 ≤ momentumNorm (sineMomentum p)
  linarith

private theorem chartProductTop_rescaled_factor (D : InfraredShellData) (w : Fin 2) (q : ℝ × ℝ) :
    shellRescaledMultiplier (chartOldUnitMultiplier 0 0 w) (infraredScale D 0) q =
      (((D.dStar.val / 2 : ℝ) : ℂ) *
        (Complex.exp (chartRescaledPhaseMap D 0 q) * (shellLift 0 (chartRescaledPhysicalMap D q) : ℂ))) *
        (chartNormalizedSineDenominator D 0 w q)⁻¹ := by
  rw [shellRescaledMultiplier, chartOldUnitMultiplier, chartCellMultiplier_eq, chartRescaledPhaseMap_apply,
    chartRescaledPhysicalMap_scale, chartNormalizedSineDenominator]
  simp only [infraredScale, radius, pow_zero, inv_one, one_smul, Complex.ofReal_one,
    zero_mul, add_zero, mul_one, one_mul, div_eq_mul_inv, mul_inv_rev]
  push_cast
  ring

private theorem chartProductTop_rescaled_support (D : InfraredShellData) (w : Fin 2) :
    Function.support (shellRescaledMultiplier (chartOldUnitMultiplier 0 0 w) (infraredScale D 0)) ⊆
      Metric.closedBall 0 (chartProductTopRadius D) := by
  intro q hq
  let p := chartRescaledPhysicalMap D q
  have h : shellLift 0 p ≠ 0 := by
    intro hh
    apply hq
    rw [chartProductTop_rescaled_factor]
    simp [p, hh]
  obtain ⟨h₁, h₂, _⟩ := chartProductTop_shell_support D q h
  have hsum : p.1 + p.2 = -D.dStar.val * q.1 := by
    simp only [p, chartRescaledPhysicalMap_apply, chartCellMomentum, Prod.smul_def,
      smul_eq_mul]
    ring
  have hsub : p.1 - p.2 = -D.dStar.val * q.2 := by
    simp only [p, chartRescaledPhysicalMap_apply, chartCellMomentum, Prod.smul_def,
      smul_eq_mul]
    ring
  have hx := (abs_add_le p.1 p.2).trans (add_le_add h₁ h₂)
  have hy := (abs_sub p.1 p.2).trans (add_le_add h₁ h₂)
  rw [hsum, abs_mul, abs_neg, abs_of_pos D.dStar.property] at hx
  rw [hsub, abs_mul, abs_neg, abs_of_pos D.dStar.property] at hy
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hs := D.dStar.property
  refine (max_le ?_ ?_).trans (le_max_right _ _)
  · apply (le_div_iff₀ (by positivity : 0 < 3 * D.dStar.val)).mpr
    nlinarith only [hx]
  · apply (le_div_iff₀ (by positivity : 0 < 3 * D.dStar.val)).mpr
    nlinarith only [hy]

private theorem chartProductTop_denominator_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (w : Fin 2) (q : ℝ × ℝ), ‖q‖ ≤ chartProductTopRadius D →
      ∀ a b : ℕ, ‖shellMultiPartial (chartNormalizedSineDenominator D 0 w) (a, b) q‖ ≤
        A * B ^ (a + b) * ((a + b).factorial : ℝ) ^ 2 := by
  let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D)
  let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D)
  let L := max 1 (max ‖L₁‖ ‖L₂‖)
  let R := L * chartProductTopRadius D
  have hL₁ : ‖L₁‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : ‖L₂‖ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL : 1 ≤ L := le_max_left _ _
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hL (le_max_left _ _)
  refine ⟨2 * R, L, by positivity, zero_lt_one.trans_le hL, ?_⟩
  intro w q hq a b
  let f := chartNormalizedSineDenominator D 0 w
  let c : ℂ := if plusChirality (chartFirstMajorana w) then 1 else -1
  let g (T : (ℝ × ℝ) →L[ℝ] ℝ) (u : ℝ × ℝ) := (Real.sin (T u) : ℂ)
  have hc : ‖c‖ = 1 := by unfold c; split_ifs <;> simp
  have hg (T : (ℝ × ℝ) →L[ℝ] ℝ) : ContDiff ℝ ∞ (g T) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp T.contDiff)
  have hgj (T : (ℝ × ℝ) →L[ℝ] ℝ) (hT : ‖T‖ ≤ L) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (g T) q‖ ≤ R * L ^ n := by
    have hTq : |T q| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (T.le_opNorm q).trans (mul_le_mul hT hq (norm_nonneg _) (by positivity))
    have hh := chartNormalizedSin_iteratedFDeriv_le T (t := 1) (by norm_num) le_rfl R hR q hTq n
    exact (by simpa only [Complex.ofReal_one, inv_one, one_mul, g] using hh : _ ≤ R * max ‖T‖ 1 ^ n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hT hL) _) (by positivity))
  have he : f = (fun u => (-Complex.I) • g L₁ u) + (fun u => c • g L₂ u) := by
    funext u
    simp only [f, chartNormalizedSineDenominator, radius, pow_zero, inv_one,
      one_smul, Complex.ofReal_one, one_mul, chartDirac_sine_eq, Pi.add_apply, smul_eq_mul]
    rfl
  have hn (n : ℕ) : ‖iteratedFDeriv ℝ n f q‖ ≤ (2 * R) * L ^ n := by
    rw [he, iteratedFDeriv_add_apply ((hg L₁).const_smul _ |>.contDiffAt.of_le (by simp))
      ((hg L₂).const_smul _ |>.contDiffAt.of_le (by simp))]
    rw [iteratedFDeriv_const_smul_apply' ((hg L₁).contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply' ((hg L₂).contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hc, norm_neg, Complex.norm_I, one_mul, one_mul]
    linarith only [hgj L₁ hL₁ n, hgj L₂ hL₂ n]
  calc
    _ ≤ ‖iteratedFDeriv ℝ (a + b) f q‖ :=
      shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        (chartNormalizedSineDenominator_contDiff D 0 w).contDiffOn q (Set.mem_univ _) a b
    _ ≤ _ := (hn _).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (a + b))))

/-- Rescaled Gevrey bounds for the actual product-top multiplier,
including the parity phase from the doubled checkerboard cell. -/
theorem chartProductTop_rescaled_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w,
      ShellRescaledGevreyJets (chartOldUnitMultiplier 0 0 w) (infraredScale D 0) A B := by
  let P := chartRescaledPhysicalMap D
  let N (q : ℝ × ℝ) := ((D.dStar.val / 2 : ℝ) : ℂ) *
    (Complex.exp (chartRescaledPhaseMap D 0 q) * (shellLift 0 (P q) : ℂ))
  have hband : IsGevreyTwo (fun q => (shellLift 0 (P q) : ℂ)) := by
    exact isGevreyTwo_comp_continuousLinearMap (fun p => (shellLift 0 p : ℂ))
      (isGevreyTwo_ofReal (isGevreyTwo_sub (cutoffLift_gevrey 0) (cutoffLift_gevrey 1))) P
  have hNG : IsGevreyTwo N :=
    firstIntegration_isGevreyTwo_const_mul
      (isGevreyTwo_mul (firstIntegration_phase_isGevreyTwo _ (chartRescaledPhaseMap_re D 0)) hband) _
  obtain ⟨hN, A₁, B₁, hA₁, hB₁, HN⟩ := hNG
  obtain ⟨A₂, B₂, hA₂, hB₂, HS⟩ := chartProductTop_denominator_jets D
  let δ := Real.pi / 48
  let B := max B₁ (4 * B₂ * (1 + δ⁻¹ * A₂))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  refine ⟨A₁ * δ⁻¹, 2 * B, by positivity, by positivity, fun w q a b => ?_⟩
  let F := shellRescaledMultiplier (chartOldUnitMultiplier 0 0 w) (infraredScale D 0)
  let S := chartNormalizedSineDenominator D 0 w
  have hS := chartNormalizedSineDenominator_contDiff D 0 w
  have hfac : F = fun u => N u * (S u)⁻¹ := funext (chartProductTop_rescaled_factor D w)
  change ‖shellMultiPartial F (a, b) q‖ ≤ _
  by_cases hq : q ∈ tsupport F
  · have hlow : δ ≤ ‖S q‖ := by
      apply closure_minimal _ (isClosed_le continuous_const hS.continuous.norm) hq
      intro u hu
      apply chartProductTop_denominator_lower
      intro hh
      apply hu
      rw [hfac]
      simp [N, P, hh]
    have hqR : ‖q‖ ≤ chartProductTopRadius D := by
      have he := closure_minimal (chartProductTop_rescaled_support D w) Metric.isClosed_closedBall hq
      simpa only [Metric.mem_closedBall, dist_zero_right] using he
    let U := {x | S x ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hS.continuous continuous_const
    have hqU : q ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hInv := shellMultiPartial_inverse_gevreyTwo hU hS.contDiffOn (fun _ hu => hu)
      q hqU δ A₂ B₂ hδ hA₂ hB₂ hlow (HS w q hqR)
    rw [hfac]
    refine shellMultiPartial_mul_gevreyTwo_bound hU hN.contDiffOn (hS.contDiffOn.inv (fun _ hu => hu))
      q hqU A₁ δ⁻¹ B hA₁.le (by positivity) hB.le ?_ ?_ a b
    · intro i j
      exact ((shellMultiPartial_norm_le_iteratedFDeriv hU hN.contDiffOn q hqU i j).trans
        (HN _ q)).trans (by gcongr; exact le_max_left _ _)
    · intro i j
      exact (hInv i j).trans (by gcongr; exact le_max_right _ _)
  · rw [shellMultiPartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hq) a b]
    by_cases hab : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      positivity
    · have hzero : shellMultiPartial (0 : ℝ × ℝ → ℂ) (a, b) q = 0 :=
        congrFun (shellMultiPartial_const a b 0 (by omega)) q
      rw [hzero, norm_zero]
      positivity

end TiltedIsing.Impl.Reference.GMT17Native
