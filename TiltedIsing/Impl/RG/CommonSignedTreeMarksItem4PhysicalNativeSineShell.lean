-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineGram
import all TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
import Mathlib.Tactic

/-! # Displaced weighted lines of the native old-unit ratio variation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory
open scoped BigOperators InnerProductSpace

private theorem chartRatioSineWickCovariance_eq_multiplier (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} {extra : Option ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) (hu : ∀ v ∈ extra, ‖v‖ ≤ 1 / 2)
    (a b : Option (Fin 2)) (l m : JetLeg) (x y : Position)
    (h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
    sineWickCovariance (chartRatioProductPairing j z ξ extra).value a b (l, x) (m, y) =
      let s := infraredScale D j
      (chartMarkPhase l.1 a * chartMarkPhase m.1 b *
        (chartSineMarkScale s a : ℂ) * (chartSineMarkScale s b : ℂ)) *
        jetShellMultiplierJets (fun w => jetShellInverseDensity 1
          (chartRatioMarkedMultiplier s a b j z ξ extra w))
          l.2 m.2 (infraredLabelFlavor l.1) (x - y) := by
  classical
  let w := infraredLabelFlavor l.1
  let s := infraredScale D j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hα : l.1 = jetBlackLabel w := jetLabel_even_eq_black l.1 h.1
  have hβ : m.1 = jetWhiteLabel w :=
    (jetLabel_odd_eq_white m.1 h.2.1).trans (congrArg _ h.2.2.symm)
  let G := chartRatioProductMultiplier j z ξ extra
  let density (q : ℂ) := jetLegMultiplier (jetBlackLabel w) l.2 (q.re, q.im) *
    jetLegMultiplier (jetWhiteLabel w) m.2 (q.re, q.im) * jetShellInverseDensity 1 (G w) q
  let P (u v : Bool) (q : ℂ) :=
    (sineWickWeight a u : ℂ) * (sineWickWeight b v : ℂ) *
      (jetShellPhase (jetBlackLabel w) q (jetShellSite (sineWickSite a x u)) *
       jetShellPhase (jetWhiteLabel w) q (jetShellSite (sineWickSite b y v))) * density q
  have hG := chartRatioProductMultiplier_contDiff D hj hz hξ hu w
  have hGc := chartRatioProductMultiplier_hasCompactSupport D hj z ξ extra w
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hd : Continuous (jetShellInverseDensity 1 (G w)) := by
    unfold jetShellInverseDensity
    exact continuous_const.mul (hG.continuous.comp e.continuous)
  have hdc : HasCompactSupport (jetShellInverseDensity 1 (G w)) := by
    unfold jetShellInverseDensity
    exact (hGc.comp_homeomorph e).mul_left
  have hp (α : Fin 4) (u : Position) : Continuous (fun q : ℂ => jetShellPhase α q (jetShellSite u)) := by
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))))
  have hI (u v : Bool) : Integrable (P u v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply (continuous_const.mul ((hp _ _).mul (hp _ _))).mul
      exact (((jetLegMultiplier_contDiff _ _).continuous.comp e.continuous).mul
        ((jetLegMultiplier_contDiff _ _).continuous.comp e.continuous)).mul hd
    · exact hdc.mul_left.mul_left
  have he (u v : Bool) :
      (sineWickWeight a u : ℂ) * (sineWickWeight b v : ℂ) *
        (chartRatioProductPairing j z ξ extra).value (l, sineWickSite a x u) (m, sineWickSite b y v) =
          ∫ q, P u v q := by
    change _ * jetKernelOneStepShellPairing _ _ _ = _
    rw [jetKernelOneStepShellPairing, ite_eq_left h]
    unfold jetShellMultiplierJets
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    rw [← jetShellPhase_black_white w q]
    dsimp only [P, density, G, w]
    ring
  simp only [sineWickCovariance, he, ← integral_finsetSum _ (fun u _ => hI _ u),
    ← integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hI u v)]
  simp only [jetShellMultiplierJets, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  have hprod :
      (∑ u : Bool, ∑ v : Bool, P u v q) =
        (∑ u : Bool, (sineWickWeight a u : ℂ) *
          jetShellPhase (jetBlackLabel w) q (jetShellSite (sineWickSite a x u))) *
        (∑ v : Bool, (sineWickWeight b v : ℂ) *
          jetShellPhase (jetWhiteLabel w) q (jetShellSite (sineWickSite b y v))) * density q := by
    simp only [P, Fintype.sum_bool]
    ring
  rw [hprod, chartSineWickPhase_sum, chartSineWickPhase_sum, hα, hβ]
  simp only [infraredLabelFlavor_jetBlackLabel]
  rw [← jetShellPhase_black_white w q x y]
  have ha₀ : (chartSineMarkScale s a : ℂ) ≠ 0 :=
    by exact_mod_cast (chartSineMarkScale_pos hs a).ne'
  have hb₀ : (chartSineMarkScale s b : ℂ) ≠ 0 :=
    by exact_mod_cast (chartSineMarkScale_pos hs b).ne'
  dsimp only [s] at ha₀ hb₀
  simp only [density, G, jetShellInverseDensity, chartRatioMarkedMultiplier]
  field_simp [ha₀, hb₀]

private theorem chartRatioSineWickCovariance_norm_eq (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} {extra : Option ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) (hu : ∀ v ∈ extra, ‖v‖ ≤ 1 / 2)
    (a b : Option (Fin 2)) (l m : JetLeg) (x : Position)
    (h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
    let s := infraredScale D j
    ‖sineWickCovariance (chartRatioProductPairing j z ξ extra).value a b (l, x) (m, 0)‖ =
      (chartSineMarkScale s a * chartSineMarkScale s b) *
        ‖jetShellMultiplierJets (fun w => jetShellInverseDensity 1
          (chartRatioMarkedMultiplier s a b j z ξ extra w))
          l.2 m.2 (infraredLabelFlavor l.1) x‖ := by
  intro s
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  rw [chartRatioSineWickCovariance_eq_multiplier D hj hz hξ hu a b l m x 0 h]
  dsimp only
  rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_mul, chartMarkPhase_norm, chartMarkPhase_norm,
    one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (chartSineMarkScale_pos hs a), abs_of_pos (chartSineMarkScale_pos hs b)]

private theorem chartRatioSineWickCovariance_eq_zero_of_mask {j : ℕ} (z ξ : ℂ) (extra : Option ℂ)
    (a b : Option (Fin 2)) (l m : JetLeg) (x y : Position)
    (h : ¬ (l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1)) :
    sineWickCovariance (chartRatioProductPairing j z ξ extra).value a b (l, x) (m, y) = 0 := by
  simp [sineWickCovariance, chartRatioProductPairing, jetKernelOneStepShellPairingData,
    jetKernelOneStepShellPairing, h]

private theorem chartRatioSineWickWeighted_of_line (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} {extra : Option ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) (hu : ∀ v ∈ extra, ‖v‖ ≤ 1 / 2)
    (C W : ℝ) (hc : 0 ≤ C) (l m : JetLeg) (a b : Option (Fin 2)) :
    let s := infraredScale D j
    let F (x : Position) := ‖jetShellMultiplierJets (fun w => jetShellInverseDensity 1
        (chartRatioMarkedMultiplier s a b j z ξ extra w)) l.2 m.2 (infraredLabelFlavor l.1) x‖ *
          jetKernelOneStepLineWeight W s x
    let N (x : Position) := ‖sineWickCovariance (chartRatioProductPairing j z ξ extra).value a b (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight W s x
    Summable F → (∑' x, F x) ≤ C * s ^ (l.2.order + m.2.order) / s →
      Summable N ∧ (∑' x, N x) ≤ (C / s) *
        ((a.elim 1 (fun _ => chartInnerLineRadius D * s)) * s ^ l.2.order) *
        ((b.elim 1 (fun _ => chartInnerLineRadius D * s)) * s ^ m.2.order) := by
  intro s F N ht hB
  let M := chartInnerLineRadius D
  have hM : 1 ≤ M := le_max_left _ _
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hMult (d : Option (Fin 2)) : chartSineMarkScale s d ≤ d.elim 1 (fun _ => M * s) := by
    cases d with
    | none => exact le_rfl
    | some _ => exact le_mul_of_one_le_left hs.le hM
  by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · let A := chartSineMarkScale s a
    let B := chartSineMarkScale s b
    have hA : 0 < A := chartSineMarkScale_pos hs a
    have hB₀ : 0 < B := chartSineMarkScale_pos hs b
    have he (x : Position) : N x = (A * B) * F x := by
      change _ * _ = (A * B) * (_ * _)
      rw [chartRatioSineWickCovariance_norm_eq D hj hz hξ hu a b l m x h, mul_assoc]
    have hN : N = fun x => (A * B) * F x := funext he
    rw [hN]
    refine ⟨ht.mul_left (A * B), ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
    have hn : 0 ≤ C * s ^ (l.2.order + m.2.order) / s := by positivity
    have hp := mul_le_mul (hMult a) (hMult b) hB₀.le (hA.le.trans (hMult a))
    refine (mul_le_mul_of_nonneg_right hp hn).trans_eq ?_
    rw [pow_add]
    ring
  · have hf : N = fun _ => 0 := by
      funext x
      change ‖sineWickCovariance (chartRatioProductPairing j z ξ extra).value a b (l, x) (m, 0)‖ * _ = _
      rw [chartRatioSineWickCovariance_eq_zero_of_mask z ξ extra a b l m x 0 h, norm_zero, zero_mul]
    rw [hf, tsum_zero]
    refine ⟨summable_zero, ?_⟩
    have hMp := chartInnerLineRadius_pos D
    cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] <;> positivity

private theorem chartRatioSineWick_none_none {j : ℕ} (z ξ : ℂ) (extra : Option ℂ) (l m : JetLeg) (x y : Position) :
    sineWickCovariance (chartRatioProductPairing j z ξ extra).value none none (l, x) (m, y) =
      (chartRatioProductPairing j z ξ extra).value (l, x) (m, y) := by
  simp [sineWickCovariance, sineWickWeight, sineWickSite]

/-- Uniform weighted bounds for both displaced endpoints of the signed ratio
variation, with the two displaced Gram vectors in one Fourier realization.
The normalized secant and quadratic remainder share these constants. -/
theorem chartRatioProduct_sineBranchShellControl (D : InfraredShellData) :
    ∃ c₁ cΓ κ₀ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {z ξ : ℂ} {extra : Option ℂ}, ‖z‖ ≤ 1 / 2 → ‖ξ‖ ≤ 1 / 2 →
      (∀ v ∈ extra, ‖v‖ ≤ 1 / 2) →
      Nonempty (SineBranchShellControl (chartRatioProductPairing j z ξ extra)
        κ (infraredScale D j) c₁ cΓ (chartInnerLineRadius D)) := by
  obtain ⟨C, cap, hC, hcap, hdec⟩ := chartRatioMarkedMultiplier_weighted_lines D
  let M := chartInnerLineRadius D
  let cΓ := (1 + ((2 * Real.pi) ^ 2)⁻¹ * (12 * D.dStar.val *
      (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)) * M ^ 4
  have hMp : 0 < M := chartInnerLineRadius_pos D
  have hcΓ : 0 < cΓ := by
    have h := D.dStar.property
    dsimp only [cΓ]
    positivity
  refine ⟨C, cΓ, cap, hC, hcΓ, hcap, ?_⟩
  intro κ hκ hκcap j hj z ξ extra hz hξ hu
  let s := infraredScale D j
  let g := chartRatioProductPairing j z ξ extra
  let W := κ * Real.sqrt (Real.sqrt 2)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hl (l m : JetLeg) (a b : Option (Fin 2)) :=
    chartRatioSineWickWeighted_of_line D hj hz hξ hu C W hC.le l m a b
      (hdec hκ hκcap hj hz hξ hu (infraredLabelFlavor l.1) a b l.2 m.2).1
      (hdec hκ hκcap hj hz hξ hu (infraredLabelFlavor l.1) a b l.2 m.2).2
  have hbase (l m : JetLeg) :
      let F (x : Position) := ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight W s x
      Summable F ∧ (∑' x, F x) ≤ C * s ^ (l.2.order + m.2.order) / s := by
    have h := hl l m none none
    simp only [chartRatioSineWick_none_none, Option.elim_none, one_mul] at h
    rw [pow_add]
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  obtain ⟨S, hS⟩ := chartRatioProductPairing_treeControl_of_line D hj hz hξ hu (κ := W)
    (by positivity) hC hbase
  exact ⟨⟨S, M * s, by positivity, le_rfl, hS, hl⟩⟩

end TiltedIsing.Impl.Reference.GMT17Native
