-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import all TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
import Mathlib.Tactic

/-! # Positive-depth sine shell control of the folded chart -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory
open scoped BigOperators InnerProductSpace

private theorem chartShellPhase_add (α : Fin 4) (q : ℂ) (x y : Position) :
    jetShellPhase α q (jetShellSite (x + y)) =
      jetShellPhase α q (jetShellSite x) * jetShellPhase α q (jetShellSite y) := by
  have hsite : jetShellSite (x + y) = jetShellSite x + jetShellSite y := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [hsite]
  simp only [jetShellPhase, ← Complex.exp_add, inner_add_right]
  congr 1
  push_cast
  ring

private noncomputable def chartMarkPhase (α : Fin 4) (a : Option (Fin 2)) : ℂ :=
  a.elim 1 (fun _ => Complex.I * (jetLabelSign α : ℂ))

private theorem chartMarkPhase_norm (α : Fin 4) (a : Option (Fin 2)) :
    ‖chartMarkPhase α a‖ = 1 := by
  cases a with
  | none => exact norm_one
  | some e =>
    simp only [chartMarkPhase, Option.elim_some, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    unfold jetLabelSign
    split_ifs <;> norm_num

private theorem chartSineWickPhase_sum (α : Fin 4) (q : ℂ) (x : Position)
    (a : Option (Fin 2)) :
    (∑ u : Bool, (sineWickWeight a u : ℂ) *
      jetShellPhase α q (jetShellSite (sineWickSite a x u))) =
      jetShellPhase α q (jetShellSite x) * (chartMarkPhase α a * chartSineMark a (q.re, q.im)) := by
  cases a with
  | none => simp [sineWickWeight, sineWickSite, chartMarkPhase, chartSineMark]
  | some e =>
    simp only [Fintype.sum_bool, sineWickWeight, sineWickSite, chartMarkPhase, chartSineMark,
      Option.elim_some, Bool.false_eq_true, ite_false, ite_true, sub_eq_add_neg, chartShellPhase_add]
    have hp :
        jetShellPhase α q (jetShellSite (sineAxis e)) =
          Complex.exp (↑(jetLabelSign α * (if e = 0 then q.re else q.im)) * Complex.I) := by
      fin_cases e <;> simp [sineAxis, jetShellSite, jetShellPhase, Complex.inner] <;> ring_nf
    have hm :
        jetShellPhase α q (jetShellSite (-sineAxis e)) =
          Complex.exp (↑(-(jetLabelSign α * (if e = 0 then q.re else q.im))) * Complex.I) := by
      fin_cases e <;> simp [sineAxis, jetShellSite, jetShellPhase, Complex.inner] <;> ring_nf
    rw [hp, hm, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    unfold jetLabelSign
    split_ifs <;> simp [Real.sin_neg, Real.cos_neg] <;> ring

private theorem chartSineWickCovariance_eq_multiplier (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (a b : Option (Fin 2)) (l m : JetLeg) (x y : Position)
    (h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
    sineWickCovariance (chartOldUnitPairingData j z).value a b (l, x) (m, y) =
      let s := infraredScale D j
      (chartMarkPhase l.1 a * chartMarkPhase m.1 b *
        (chartSineMarkScale s a : ℂ) * (chartSineMarkScale s b : ℂ)) *
        jetShellMultiplierJets (fun w => jetShellInverseDensity 1
          (chartNormalizedMarkedMultiplier s a b j z w))
          l.2 m.2 (infraredLabelFlavor l.1) (x - y) := by
  classical
  let w := infraredLabelFlavor l.1
  let s := infraredScale D j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hα : l.1 = jetBlackLabel w := jetLabel_even_eq_black l.1 h.1
  have hβ : m.1 = jetWhiteLabel w :=
    (jetLabel_odd_eq_white m.1 h.2.1).trans (congrArg _ h.2.2.symm)
  let G := chartOldUnitMultiplier j z
  let density (q : ℂ) := jetLegMultiplier (jetBlackLabel w) l.2 (q.re, q.im) *
    jetLegMultiplier (jetWhiteLabel w) m.2 (q.re, q.im) * jetShellInverseDensity 1 (G w) q
  let P (u v : Bool) (q : ℂ) :=
    (sineWickWeight a u : ℂ) * (sineWickWeight b v : ℂ) *
      (jetShellPhase (jetBlackLabel w) q (jetShellSite (sineWickSite a x u)) *
       jetShellPhase (jetWhiteLabel w) q (jetShellSite (sineWickSite b y v))) * density q
  have hG := chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w
  have hGc := chartOldUnitMultiplier_hasCompactSupport D hj z w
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
        (chartOldUnitPairingData j z).value (l, sineWickSite a x u) (m, sineWickSite b y v) =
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
  simp only [density, G, jetShellInverseDensity, chartNormalizedMarkedMultiplier]
  field_simp [ha₀, hb₀]

/-- The previous-field-unit chart pairing is exactly the folded density
with its incoming factor divided out. -/
theorem chartTwoStartUnit_oldUnitPair_eq (D : InfraredShellData) {j : ℕ} (H : Hist j) :
    (chartTwoStartUnitCandidate D).oldUnitPair H =
      chartOldUnitPairingData j (KernelChart.z H) := by
  apply pairing_ext
  funext l m
  unfold KernelChart.oldUnitPair rescalePairing KernelChart.pair chartOldUnitPairingData
  change _ * jetKernelOneStepShellPairing _ l m = jetKernelOneStepShellPairing _ l m
  unfold jetKernelOneStepShellPairing
  split_ifs
  · unfold jetShellMultiplierJets
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [chartOldUnitMultiplier, jetShellInverseDensity, chartTwoStartUnitCandidate, chartCellCandidate]
    ring
  · simp

private theorem chartSineWickCovariance_norm_eq (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (a b : Option (Fin 2)) (l m : JetLeg) (x : Position)
    (h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
    let s := infraredScale D j
    ‖sineWickCovariance (chartOldUnitPairingData j z).value a b (l, x) (m, 0)‖ =
      (chartSineMarkScale s a * chartSineMarkScale s b) *
        ‖jetShellMultiplierJets (fun w => jetShellInverseDensity 1
          (chartNormalizedMarkedMultiplier s a b j z w))
          l.2 m.2 (infraredLabelFlavor l.1) x‖ := by
  intro s
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  rw [chartSineWickCovariance_eq_multiplier D hj hz a b l m x 0 h]
  dsimp only
  rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_mul, chartMarkPhase_norm, chartMarkPhase_norm,
    one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (chartSineMarkScale_pos hs a), abs_of_pos (chartSineMarkScale_pos hs b)]

private theorem chartSineWickCovariance_eq_zero_of_mask {j : ℕ} (z : ℂ)
    (a b : Option (Fin 2)) (l m : JetLeg) (x y : Position)
    (h : ¬ (l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1)) :
    sineWickCovariance (chartOldUnitPairingData j z).value a b (l, x) (m, y) = 0 := by
  simp [sineWickCovariance, chartOldUnitPairingData, jetKernelOneStepShellPairingData,
    jetKernelOneStepShellPairing, h]

private theorem chartSineWickWeighted_of_line (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (C W : ℝ) (hc : 0 ≤ C) (l m : JetLeg) (a b : Option (Fin 2)) :
    let s := infraredScale D j
    let F (x : Position) := ‖jetShellMultiplierJets (fun w => jetShellInverseDensity 1
        (chartNormalizedMarkedMultiplier s a b j z w)) l.2 m.2 (infraredLabelFlavor l.1) x‖ *
          jetKernelOneStepLineWeight W s x
    let N (x : Position) := ‖sineWickCovariance (chartOldUnitPairingData j z).value a b (l, x) (m, 0)‖ *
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
      rw [chartSineWickCovariance_norm_eq D hj hz a b l m x h, mul_assoc]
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
      change ‖sineWickCovariance (chartOldUnitPairingData j z).value a b (l, x) (m, 0)‖ * _ = _
      rw [chartSineWickCovariance_eq_zero_of_mask z a b l m x 0 h, norm_zero, zero_mul]
    rw [hf, tsum_zero]
    refine ⟨summable_zero, ?_⟩
    have hMp := chartInnerLineRadius_pos D
    cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] <;> positivity

private theorem chartSineWick_none_none {j : ℕ} (z : ℂ) (l m : JetLeg) (x y : Position) :
    sineWickCovariance (chartOldUnitPairingData j z).value none none (l, x) (m, y) =
      (chartOldUnitPairingData j z).value (l, x) (m, y) := by
  simp [sineWickCovariance, sineWickWeight, sineWickSite]

/-- Uniform sine shell control at every positive depth for admissible
incoming ratios in the calibrated folded chart. -/
theorem chartTwoStartUnit_sineBranchShellControl (D : InfraredShellData) :
    ∃ c₁ cΓ κ₀ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → ∀ {j : ℕ}, 1 ≤ j → ∀ H : Hist j,
        ‖KernelChart.z H‖ ≤ 1 / 2 →
        Nonempty (SineBranchShellControl ((chartTwoStartUnitCandidate D).oldUnitPair H)
          κ (infraredScale D j) c₁ cΓ (chartInnerLineRadius D)) := by
  obtain ⟨C, cap, hC, hcap, hdec⟩ := chartNormalizedMarkedMultiplier_weighted_lines D
  let M := chartInnerLineRadius D
  let cΓ := (1 + ((2 * Real.pi) ^ 2)⁻¹ * (3 * D.dStar.val *
      (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)) * M ^ 4
  have hMp : 0 < M := chartInnerLineRadius_pos D
  have hcΓ : 0 < cΓ := by
    have h := D.dStar.property
    dsimp only [cΓ]
    positivity
  refine ⟨C, cΓ, cap, hC, hcΓ, hcap, ?_⟩
  intro κ hκ hκcap j hj H hz
  let z := KernelChart.z H
  let s := infraredScale D j
  let g := chartOldUnitPairingData j z
  let W := κ * Real.sqrt (Real.sqrt 2)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hl (l m : JetLeg) (a b : Option (Fin 2)) :=
    chartSineWickWeighted_of_line D hj hz C W hC.le l m a b
      (hdec hκ hκcap hj hz (infraredLabelFlavor l.1) a b l.2 m.2).1
      (hdec hκ hκcap hj hz (infraredLabelFlavor l.1) a b l.2 m.2).2
  have hbase (l m : JetLeg) :
      let F (x : Position) := ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight W s x
      Summable F ∧ (∑' x, F x) ≤ C * s ^ (l.2.order + m.2.order) / s := by
    have h := hl l m none none
    simp only [chartSineWick_none_none, Option.elim_none, one_mul] at h
    rw [pow_add]
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  obtain ⟨S, hS⟩ := chartOldUnitPairing_treeControl_of_line D hj hz (κ := W)
    (by positivity) hC hbase
  rw [chartTwoStartUnit_oldUnitPair_eq]
  exact ⟨⟨S, M * s, by positivity, le_rfl, hS, hl⟩⟩

end TiltedIsing.Impl.Reference.GMT17Native
