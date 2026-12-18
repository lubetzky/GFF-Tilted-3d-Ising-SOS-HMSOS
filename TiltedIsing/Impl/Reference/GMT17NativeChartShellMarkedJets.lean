-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartShellJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellDenominator
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledJets
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
import Mathlib.Tactic

/-! # Weighted Fourier lines with zero, one or two centered differences -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped ContDiff Topology

/-- The engineering factor carried by one optional centered displacement. -/
noncomputable def chartSineMarkScale (s : ℝ) (a : Option (Fin 2)) : ℝ :=
  a.elim 1 (fun _ => s)

/-- The sine of the coordinate of the optional displacement. -/
noncomputable def chartSineMark (a : Option (Fin 2)) (q : ℝ × ℝ) : ℂ :=
  a.elim 1 (fun e => Real.sin (if e = 0 then q.1 else q.2))

private noncomputable def chartRescaledSineMark (s : ℝ) (a : Option (Fin 2))
    (q : ℝ × ℝ) : ℂ :=
  (chartSineMarkScale s a : ℂ)⁻¹ * chartSineMark a (s • q)

private theorem chartEngineeringScale_le_one (D : InfraredShellData) (j : ℕ) :
    infraredScale D j ≤ 1 := by
  refine (infraredScale_le_dStar D j).trans ?_
  linarith [D.chart_radius, Real.pi_lt_four]

private theorem chartSineMarkScale_pos {s : ℝ} (hs : 0 < s) (a : Option (Fin 2)) :
    0 < chartSineMarkScale s a := by cases a <;> simp [chartSineMarkScale, hs]

private theorem chartSineMark_contDiff (a : Option (Fin 2)) : ContDiff ℝ ∞ (chartSineMark a) := by
  cases a with
  | none => exact contDiff_const
  | some e =>
    fin_cases e
    · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)

private theorem chartRescaledSineMark_contDiff (s : ℝ) (a : Option (Fin 2)) :
    ContDiff ℝ ∞ (chartRescaledSineMark s a) :=
  contDiff_const.mul ((chartSineMark_contDiff a).comp (contDiff_id.const_smul s))

private theorem chartRescaledSineMark_jet_bound {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (M : ℝ) (hM : 1 ≤ M) (a : Option (Fin 2)) (q : ℝ × ℝ) (hq : ‖q‖ ≤ M)
    (i k : ℕ) :
    ‖shellMultiPartial (chartRescaledSineMark s a) (i, k) q‖ ≤ M := by
  have h := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
    (chartRescaledSineMark_contDiff s a).contDiffOn q (Set.mem_univ _) i k
  refine h.trans ?_
  cases a with
  | none =>
    rw [show chartRescaledSineMark s none = (fun _ : ℝ × ℝ => (1 : ℂ)) from by
      funext u
      simp [chartRescaledSineMark, chartSineMarkScale, chartSineMark]]
    cases hn : i + k with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_one] using hM
    | succ n =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hM
  | some e =>
    let L := if e = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL : ‖L‖ ≤ 1 := by
      fin_cases e <;> apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num) <;>
        intro x
      · exact le_trans (norm_fst_le x) (by simp)
      · exact le_trans (norm_snd_le x) (by simp)
    have hqL : |L q| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans hq
    have hf : chartRescaledSineMark s (some e) =
        fun u => (s : ℂ)⁻¹ * (Real.sin (s * L u) : ℂ) := by
      funext u
      fin_cases e <;> rfl
    rw [hf]
    simpa only [max_eq_right hL, one_pow, mul_one] using
      chartNormalizedSin_iteratedFDeriv_le L hs hs₁ M hM q hqL (i + k)

/-- The old-unit folded multiplier with the sine marks divided by their
engineering factors. The actual line is recovered by multiplying back
the two factors and the orientation signs. -/
noncomputable def chartNormalizedMarkedMultiplier (s : ℝ) (a b : Option (Fin 2))
    (j : ℕ) (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  chartOldUnitMultiplier j z w q *
    (((chartSineMarkScale s a : ℂ)⁻¹ * chartSineMark a q) *
      ((chartSineMarkScale s b : ℂ)⁻¹ * chartSineMark b q))

private theorem chartMarkedMultiplier_rescaled (s : ℝ) (a b : Option (Fin 2))
    (j : ℕ) (z : ℂ) (w : Fin 2) :
    shellRescaledMultiplier (chartNormalizedMarkedMultiplier s a b j z w) s = fun q =>
      shellRescaledMultiplier (chartOldUnitMultiplier j z w) s q *
        (chartRescaledSineMark s a q * chartRescaledSineMark s b q) := by
  funext q
  simp only [shellRescaledMultiplier, chartNormalizedMarkedMultiplier, chartRescaledSineMark,
    mul_assoc]

private theorem chartMarkedMultiplier_contDiff {j : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (s : ℝ) (a b : Option (Fin 2)) (w : Fin 2) :
    ContDiff ℝ ∞ (chartNormalizedMarkedMultiplier s a b j z w) :=
  (chartOldUnitMultiplier_contDiff j hz w).mul
    ((contDiff_const.mul (chartSineMark_contDiff a)).mul
      (contDiff_const.mul (chartSineMark_contDiff b)))

/-- Displacing either endpoint preserves the common rescaled support. -/
theorem chartNormalizedMarkedMultiplier_rescaled_support (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z : ℂ) (w : Fin 2) (a b : Option (Fin 2)) :
    let s := infraredScale D j
    Function.support (shellRescaledMultiplier (chartNormalizedMarkedMultiplier s a b j z w) s) ⊆
      Metric.closedBall 0 (chartInnerLineRadius D) := by
  intro s x hx
  apply chartOldUnitMultiplier_rescaled_support D hj z w
  exact left_ne_zero_of_mul (by rwa [chartMarkedMultiplier_rescaled] at hx)

/-- The mark factors have one common Gevrey budget after normalizing
each displaced leaf by one power of the shell scale. -/
theorem chartNormalizedMarkedMultiplier_rescaled_jets (D : InfraredShellData) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 →
      ∀ w a b, let s := infraredScale D j
        ShellRescaledGevreyJets (chartNormalizedMarkedMultiplier s a b j z w) s C B := by
  obtain ⟨A, B, hA, hB, hbase⟩ := chartOldUnitMultiplier_rescaled_jets D
  let M := chartInnerLineRadius D
  let R := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  refine ⟨A * (M * M), 4 * R, by positivity, by positivity, ?_⟩
  intro j hj z hz w a b s q i k
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  let F := shellRescaledMultiplier (chartOldUnitMultiplier j z w) s
  rw [chartMarkedMultiplier_rescaled]
  change ‖shellMultiPartial (fun q => F q * _) (i, k) q‖ ≤ _
  by_cases hq : ‖q‖ ≤ M
  · have hf := shellRescaledMultiplier_contDiff
      (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w) s
    have hmark (d : Option (Fin 2)) (i k : ℕ) :
        ‖shellMultiPartial (chartRescaledSineMark s d) (i, k) q‖ ≤
          M * R ^ (i + k) * ((i + k).factorial : ℝ) ^ 2 := by
      have h₁ : 1 ≤ R ^ (i + k) := one_le_pow₀ hR
      have h₂ : (1 : ℝ) ≤ ((i + k).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (i + k)
      refine (chartRescaledSineMark_jet_bound hs (chartEngineeringScale_le_one D j)
        M hM d q hq i k).trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le h₁ (by nlinarith))
    have hm := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ
      (chartRescaledSineMark_contDiff s a).contDiffOn
      (chartRescaledSineMark_contDiff s b).contDiffOn q (Set.mem_univ _) M M R
      (by positivity) (by positivity) hRpos.le (hmark a) (hmark b)
    refine (shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn
      ((chartRescaledSineMark_contDiff s a).mul (chartRescaledSineMark_contDiff s b)).contDiffOn
      q (Set.mem_univ _) A (M * M) (2 * R) hA.le (by positivity) (by positivity)
      ?_ hm i k).trans_eq (by ring)
    intro d e
    refine (hbase hj hz w q d e).trans ?_
    gcongr
    linarith only [le_max_right 1 B, hR]
  · have hn : q ∉ tsupport F := by
      intro h
      apply hq
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (closure_minimal (chartOldUnitMultiplier_rescaled_support D hj z w)
          Metric.isClosed_closedBall h)
    have he : (fun u => F u * (chartRescaledSineMark s a u * chartRescaledSineMark s b u))
        =ᶠ[nhds q] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hn).mono (fun _ h => by simp [h])
    rw [shellMultiPartial_congr_nhds he]
    by_cases hik : i + k = 0
    · have hi : i = 0 := by omega
      have hk : k = 0 := by omega
      subst i k
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      positivity
    · rw [congrFun (shellMultiPartial_const i k 0 (by omega)) q, norm_zero]
      positivity

/-- Weighted sums of all normalized marked Fourier lines, with constants
fixed before the depth, incoming ratio and derivative labels. -/
theorem chartNormalizedMarkedMultiplier_weighted_lines (D : InfraredShellData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {j : ℕ}, 1 ≤ j → ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 →
      ∀ w a b (l m : JetMultiIndex),
        let s := infraredScale D j
        let F (x : Position) := ‖jetShellMultiplierJets (fun v => jetShellInverseDensity 1
          (chartNormalizedMarkedMultiplier s a b j z v)) l m w x‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        Summable F ∧ (∑' x, F x) ≤ C * s ^ (l.order + m.order) / s := by
  obtain ⟨A, B, hA, hB, hjets⟩ := chartNormalizedMarkedMultiplier_rescaled_jets D
  obtain ⟨C, c, hC, hc, hdec⟩ := coefficientRgShellMultiplier_spatial_of_rescaledSupport
    (chartInnerLineRadius D) D.dStar.val A B (chartInnerLineRadius_pos D) D.dStar.property hA hB
  let T := Real.sqrt (Real.sqrt 2)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨C, c / (2 * T), hC, by positivity, ?_⟩
  intro κ hκ hcap j hj z hz w a b l m s F
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  let G := chartNormalizedMarkedMultiplier s a b j z
  have hg := chartMarkedMultiplier_contDiff (j := j) (hz.trans_lt (by norm_num)) s a b w
  have hsup := chartNormalizedMarkedMultiplier_rescaled_support D hj z w a b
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
    (hjets hj hz w a b) d e hdeg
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
