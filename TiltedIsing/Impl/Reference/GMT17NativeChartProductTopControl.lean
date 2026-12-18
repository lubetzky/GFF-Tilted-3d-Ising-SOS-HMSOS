-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopJets
public import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import all TiltedIsing.Impl.Reference.GMT17NativeChartProductTopJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import all TiltedIsing.Impl.Reference.GMT17NativeShellLine
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Weighted lines and Gram control for the product top -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory
open scoped ContDiff BigOperators ComplexConjugate InnerProductSpace TensorProduct

private theorem chartProductTop_hasCompactSupport (D : InfraredShellData) (w : Fin 2) :
    HasCompactSupport (chartOldUnitMultiplier 0 0 w) := by
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (s * chartProductTopRadius D)) ?_
  intro p hp
  have he : s • (s⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have h := chartProductTop_rescaled_support D w (show s⁻¹ • p ∈
      Function.support (shellRescaledMultiplier (chartOldUnitMultiplier 0 0 w) s) from by
    unfold Function.support shellRescaledMultiplier
    rw [Set.mem_ofPred_eq, he]
    exact mul_ne_zero (by exact_mod_cast hs.ne') hp)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul, div_le_iff₀ hs] at h
  simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm s] using h

private theorem chartProductTop_pair_summable (D : InfraredShellData) :
    ∃ κ c₁ : ℝ, 0 < κ ∧ 0 < c₁ ∧ ∀ l m : JetLeg,
      let s := infraredScale D 0
      let F (x : Position) := ‖(chartOldUnitPairingData 0 0).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s := by
  obtain ⟨A, B, hA, hB, hjets⟩ := chartProductTop_rescaled_jets D
  obtain ⟨C, c, hC, hc, hdec⟩ := coefficientRgShellMultiplier_spatial_of_rescaledSupport
    (chartProductTopRadius D) D.dStar.val A B (chartProductTopRadius_pos D) D.dStar.property hA hB
  refine ⟨c / 2, C, by positivity, hC, ?_⟩
  intro l m s F
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · let G := chartOldUnitMultiplier 0 0
    let w := infraredLabelFlavor l.1
    have hg : ContDiff ℝ ∞ (G w) := chartOldUnitMultiplier_contDiff 0 (by simp) w
    have hGc := chartProductTop_hasCompactSupport D w
    let d := l.2.val 0 + m.2.val 0
    let e := l.2.val 1 + m.2.val 1
    have hd : d + e = l.2.order + m.2.order := by
      simp [d, e, JetMultiIndex.order, Fin.sum_univ_two]
      omega
    have hdeg : d + e ≤ 4 := hd ▸ Nat.add_le_add l.2.property m.2.property
    obtain ⟨hS, hB⟩ := hdec s hs (infraredScale_le_dStar D 0) (G w) hg hGc
      (chartProductTop_rescaled_support D w) (hjets w) d e hdeg
    let H (x : Position) := Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) *
      ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (d, e) (x.1, x.2)‖
    have hpoint (x : Position) : F x ≤ H x := by
      change ‖jetKernelOneStepShellPairing _ (l, x) (m, (0 : Position))‖ * _ ≤ _
      rw [jetKernelOneStepShellPairing, ite_eq_left h, sub_zero]
      rw [jetShellMultiplierJets_eq_multiPartial G 1 w hg hGc]
      simp only [one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      unfold H
      rw [mul_comm (Real.exp _) _]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
      exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le
    have hFs : Summable F := hS.of_nonneg_of_le
      (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hpoint
    unfold infraredWeightedL1 at hB
    exact ⟨hFs, (hFs.tsum_le_tsum hpoint hS).trans (by simpa only [hd] using hB)⟩
  · have he : F = 0 := by
      funext x
      simp [F, chartOldUnitPairingData, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, h]
    rw [he]
    change Summable (fun _ : Position => (0 : ℝ)) ∧ (∑' _ : Position, (0 : ℝ)) ≤ _
    rw [tsum_zero]
    exact ⟨summable_zero, by positivity⟩

private theorem chartProductTop_momentum_le (D : InfraredShellData) (w : Fin 2)
    (q : ℝ × ℝ) (h : chartOldUnitMultiplier 0 0 w q ≠ 0) :
    momentumNorm q ≤ (2 * chartProductTopRadius D) * infraredScale D 0 := by
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have he : s • (s⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hnorm := chartProductTop_rescaled_support D w (show s⁻¹ • q ∈
      Function.support (shellRescaledMultiplier (chartOldUnitMultiplier 0 0 w) s) from by
    unfold Function.support shellRescaledMultiplier
    rw [Set.mem_ofPred_eq, he]
    exact mul_ne_zero (by exact_mod_cast hs.ne') h)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul, div_le_iff₀ hs] at hnorm
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hnorm
  have hq := momentum_le_sum_abs q
  calc
    _ ≤ _ := hq
    _ ≤ chartProductTopRadius D * s + chartProductTopRadius D * s := add_le_add hnorm.1 hnorm.2
    _ = _ := by dsimp only [s]; ring

private theorem chartProductTop_oldUnit_control (D : InfraredShellData) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      Nonempty (JetKernelTreeShellControl (chartOldUnitPairingData 0 0)
        κ (infraredScale D 0) c₁ cΓ) := by
  obtain ⟨κ, c₁, hκ, hc₁, hline⟩ := chartProductTop_pair_summable D
  let s := infraredScale D 0
  let M := 2 * chartProductTopRadius D
  let G := chartOldUnitMultiplier 0 0
  let V := Function.support (G 0) ∪ Function.support (G 1)
  let μ := volume.restrict V
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hM : 1 ≤ M := by
    dsimp only [M]
    have h := le_max_left (1 : ℝ) (4 * Real.pi / (3 * D.dStar.val))
    unfold chartProductTopRadius
    linarith
  have hG (w : Fin 2) : ContDiff ℝ ∞ (G w) := chartOldUnitMultiplier_contDiff 0 (by simp) w
  have hV : MeasurableSet V :=
    (isOpen_ne_fun (hG 0).continuous continuous_const).measurableSet.union
      (isOpen_ne_fun (hG 1).continuous continuous_const).measurableSet
  have hspec : ∀ᵐ u ∂μ, momentumNorm u ≤ M * s := by
    filter_upwards [ae_restrict_mem hV] with u hu
    rcases hu with h | h
    · exact chartProductTop_momentum_le D 0 u h
    · exact chartProductTop_momentum_le D 1 u h
  have hzero (w : Fin 2) (u : ℝ × ℝ) (hu : u ∉ V) : G w u = 0 := by
    by_contra hn
    fin_cases w
    · exact hu (Or.inl hn)
    · exact hu (Or.inr hn)
  have hint (w : Fin 2) : Integrable (adaptedShellGramSymbol G w) μ := by
    apply Integrable.restrict
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (hG w).continuous
    · exact (chartProductTop_hasCompactSupport D w).mul_left
  let g (w : Fin 2) := ∫ q, ‖adaptedShellGramSymbol G w q‖ ∂μ
  let b := 1 + max (g 0) (g 1) / s
  let cΓ := b * M ^ 4
  have hb : 0 < b := by
    have h : 0 ≤ g 0 := integral_nonneg fun _ => norm_nonneg _
    dsimp only [b]
    positivity
  have hΓ : 0 < cΓ := mul_pos hb (pow_pos (zero_lt_one.trans_le hM) _)
  have hmass (w : Fin 2) : g w ≤ b * s := by
    have he : b * s = s + max (g 0) (g 1) := by dsimp only [b]; field_simp
    rw [he]
    refine le_trans ?_ (le_add_of_nonneg_left hs.le)
    fin_cases w
    · exact le_max_left _ _
    · exact le_max_right _ _
  let hL (l : JetLeg) (x : Position) :=
    (chartFolded_density_memLp G l x μ (M * s) (hint _) hspec).1
  let hR (l : JetLeg) (x : Position) :=
    (chartFolded_density_memLp G l x μ (M * s) (hint _) hspec).2
  let L (t : JetLeg × Position) :=
    adaptedShellJetLeftColor t.1 ⊗ₜ[ℂ] (hL t.1 t.2).toLp _
  let R (t : JetLeg × Position) :=
    adaptedShellJetRightColor t.1 ⊗ₜ[ℂ] (hR t.1 t.2).toLp _
  have hcoeff (l : JetLeg) (x : Position) :
      ∀ᵐ q ∂μ, ‖adaptedShellJetLeftCoefficient l x q‖ ≤ (M * s) ^ l.2.order ∧
        ‖adaptedShellJetRightCoefficient l x q‖ ≤ (M * s) ^ l.2.order := by
    filter_upwards [hspec] with q hq
    simp only [adaptedShellJetLeftCoefficient, adaptedShellJetRightCoefficient,
      norm_mul, Complex.norm_conj, jetShellPhase_norm, one_mul]
    exact ⟨chartJetLegMultiplier_norm_le _ _ _ _ hq, chartJetLegMultiplier_norm_le _ _ _ _ hq⟩
  have hscalar (v : MeasureTheory.Lp ℂ 2 μ) (l : JetLeg)
      (hv : ‖v‖ ^ 2 ≤ ((M * s) ^ l.2.order) ^ 2 * (b * s)) :
      ‖v‖ ≤ Real.sqrt (cΓ * s) * s ^ l.2.order := by
    have horder : l.2.order ≤ 2 := l.2.property
    have hMpow : M ^ (2 * l.2.order) ≤ M ^ 4 := pow_le_pow_right₀ hM (by omega)
    have hpow : ‖v‖ ^ 2 ≤ (Real.sqrt (cΓ * s) * s ^ l.2.order) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine hv.trans ?_
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm l.2.order]
      change _ ≤ (b * M ^ 4 * s) * (s ^ l.2.order) ^ 2
      calc
        _ ≤ (M ^ 4 * (s ^ l.2.order) ^ 2) * (b * s) := by gcongr
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hpow
  let S : JetKernelTreeShellControl (chartOldUnitPairingData 0 0) κ s c₁ cΓ := by
    refine {
      gramSpace := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] MeasureTheory.Lp ℂ 2 μ
      normedGroup := inferInstance
      innerSpace := inferInstance
      left := L
      right := R
      kappa_nonneg := hκ.le
      scale_pos := hs
      line_pos := hc₁
      gram_pos := hΓ
      gram := ?_
      left_bound := ?_
      right_bound := ?_
      line_summable := fun l m => (hline l m).1
      line_bound := fun l m => (hline l m).2 }
    · intro l m
      dsimp only [L, R]
      rw [TensorProduct.inner_tmul ℂ, adaptedShellJetColor_inner]
      by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
      · have he := jetLabel_even_eq_black l.1.1 h.1
        have ho := jetLabel_odd_eq_white m.1.1 h.2.1
        let w := infraredLabelFlavor l.1.1
        have hl : l.1 = (jetBlackLabel w, l.1.2) := Prod.ext he rfl
        have hm : m.1 = (jetWhiteLabel w, m.1.2) := Prod.ext (ho.trans (congrArg _ h.2.2.symm)) rfl
        change (if l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
          infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 then
            jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v))
              l.1.2 m.1.2 w (l.2 - m.2) else 0) = _
        rw [ite_eq_left h, ite_eq_left h, one_mul]
        have hp := (chartFolded_density_inner G V w (hzero w) l.1.2 m.1.2 l.2 m.2
          (hL (jetBlackLabel w, l.1.2) l.2) (hR (jetWhiteLabel w, m.1.2) m.2)).symm
        rw [← hl, ← hm] at hp
        exact hp
      · simp [chartOldUnitPairingData, jetKernelOneStepShellPairingData,
          jetKernelOneStepShellPairing, h]
    · intro l
      dsimp only [L]
      rw [TensorProduct.norm_tmul]
      have hc : ‖adaptedShellJetLeftColor l.1‖ ≤ 1 := by
        unfold adaptedShellJetLeftColor
        split_ifs <;> simp [PiLp.norm_single]
      have h := adaptedShellJetLp_norm_sq_le (hint _) (hL l.1 l.2)
        ((hcoeff l.1 l.2).mono fun _ => And.left) (by positivity)
        (fun u => by rw [(infraredGramFactor_norms u).1, Real.sq_sqrt (norm_nonneg _)]) (hmass _) (by positivity)
      exact (mul_le_mul hc (hscalar _ _ h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · intro l
      dsimp only [R]
      rw [TensorProduct.norm_tmul]
      have hc : ‖adaptedShellJetRightColor l.1‖ ≤ 1 := by
        unfold adaptedShellJetRightColor
        split_ifs <;> simp [PiLp.norm_single]
      have h := adaptedShellJetLp_norm_sq_le (hint _) (hR l.1 l.2)
        ((hcoeff l.1 l.2).mono fun _ => And.right) (by positivity)
        (fun u => by rw [(infraredGramFactor_norms u).2, Real.sq_sqrt (norm_nonneg _)]) (hmass _) (by positivity)
      exact (mul_le_mul hc (hscalar _ _ h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  exact ⟨κ, c₁, cΓ, hκ, hc₁, hΓ, ⟨S⟩⟩

/-- The actual checkerboard top pairing at incoming ratio zero has
primitive tree-shell control. The initial local vector is arbitrary
since the pairing depends only on the scalar incoming ratio. -/
theorem chartTwoStartUnit_productTopShellControl (D : InfraredShellData) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ v : JetFlowLocalVector, Nonempty (JetKernelTreeShellControl
        ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (v, 0)))
        κ (infraredScale D 0) c₁ cΓ) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ⟨S⟩⟩ := chartProductTop_oldUnit_control D
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun v => ?_⟩
  let H : Hist 0 := fun _ => (v, 0)
  have hZ : KernelChart.z H = 0 := rfl
  have hζ : 1 + KernelChart.z H ≠ 0 := by rw [hZ, add_zero]; exact one_ne_zero
  have he : (chartTwoStartUnitCandidate D).pair H = chartOldUnitPairingData 0 0 := by
    rw [← (chartTwoStartUnitCandidate D).rescale_oldUnitPair H hζ, chartTwoStartUnit_oldUnitPair_eq, hZ]
    apply pairing_ext
    funext l m
    simp [rescalePairing]
  exact ⟨he.symm ▸ S⟩

end TiltedIsing.Impl.Reference.GMT17Native
