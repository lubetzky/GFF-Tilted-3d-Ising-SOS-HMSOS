-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineMultiplier
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import all TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import Mathlib.Tactic

/-! # One displaced Gram realization for a native ratio variation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped ComplexConjugate InnerProductSpace TensorProduct

/-- With weighted estimates on the normalized ratio variation, the folded Gram vectors
give the primitive shell and its spectral displacement bound. The Gram
budget is uniform in the depth and every ratio in the three factors. -/
theorem chartRatioProductPairing_treeControl_of_line (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} {u : Option ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) (hu : ∀ v ∈ u, ‖v‖ ≤ 1 / 2)
    {κ c₁ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 < c₁)
    (hline : ∀ l m : JetLeg,
      let s := infraredScale D j
      let F (x : Position) := ‖(chartRatioProductPairing j z ξ u).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s) :
    let s := infraredScale D j
    let M := chartInnerLineRadius D
    let cΓ := (1 + ((2 * Real.pi) ^ 2)⁻¹ * (12 * D.dStar.val *
      (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)) * M ^ 4
    ∃ S : JetKernelTreeShellControl (chartRatioProductPairing j z ξ u) κ s c₁ cΓ,
      S.HasDisplacementBound (M * s) := by
  intro s M cΓ
  let G := chartRatioProductMultiplier j z ξ u
  let V := Function.support (G 0) ∪ Function.support (G 1)
  let μ := volume.restrict V
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let b := 1 + N * (12 * D.dStar.val * (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hM : 1 ≤ M := le_max_left _ _
  have hb : 0 < b := by
    have h := D.dStar.property
    dsimp [b, N]
    positivity
  have hΓ : 0 < cΓ := mul_pos hb (pow_pos (zero_lt_one.trans_le hM) _)
  have hG (w : Fin 2) := chartRatioProductMultiplier_contDiff D hj hz hξ hu w
  have hV : MeasurableSet V :=
    (isOpen_ne_fun (hG 0).continuous continuous_const).measurableSet.union
      (isOpen_ne_fun (hG 1).continuous continuous_const).measurableSet
  have hcover (u : ℝ × ℝ) (hu : u ∈ V) :
      ∃ w, chartCellMultiplier j z w u ≠ 0 := by
    rcases hu with h | h
    · refine ⟨0, fun hzero => h ?_⟩
      simp [G, chartRatioProductMultiplier, chartOldUnitMultiplier, hzero]
    · refine ⟨1, fun hzero => h ?_⟩
      simp [G, chartRatioProductMultiplier, chartOldUnitMultiplier, hzero]
  have hspec : ∀ᵐ u ∂μ, momentumNorm u ≤ M * s := by
    filter_upwards [ae_restrict_mem hV] with u hu
    obtain ⟨w, hw⟩ := hcover u hu
    exact (chartCellMultiplier_inner_radius_of_ne_zero D hj z w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
  have hzero (w : Fin 2) (u : ℝ × ℝ) (hu : u ∉ V) : G w u = 0 := by
    by_contra hn
    fin_cases w
    · exact hu (Or.inl hn)
    · exact hu (Or.inr hn)
  have hint (w : Fin 2) : Integrable (adaptedShellGramSymbol G w) μ := by
    apply Integrable.restrict
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (hG w).continuous
    · exact (chartRatioProductMultiplier_hasCompactSupport D hj z ξ u w).mul_left
  have hmass (w : Fin 2) : (∫ q, ‖adaptedShellGramSymbol G w q‖ ∂μ) ≤ b * s := by
    rw [show (fun q => ‖adaptedShellGramSymbol G w q‖) = fun q => N * ‖G w q‖ by
      funext q
      simp [adaptedShellGramSymbol, N, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹)]]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by simp [hzero w q hq])]
    have hle (q : ℝ × ℝ) : ‖G w q‖ ≤ 4 * ‖chartOldUnitMultiplier j z w q‖ := by
      have hOpt : ‖u.elim (1 : ℂ) (fun v => chartRatioFactor j v q)‖ ≤ 2 := by
        cases u with
        | none => simp
        | some v => exact chartRatioFactor_norm_le j (hu v (by simp)) q
      change ‖chartOldUnitMultiplier j z w q *
        (chartRatioFactor j ξ q * u.elim 1 (fun v => chartRatioFactor j v q))‖ ≤ _
      rw [norm_mul, norm_mul]
      calc
        _ ≤ ‖chartOldUnitMultiplier j z w q‖ * (2 * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (chartRatioFactor_norm_le j hξ q)
            hOpt (norm_nonneg _) (by norm_num)) (norm_nonneg _)
        _ = _ := by ring
    have hInt (w : Fin 2) : Integrable (fun q => ‖G w q‖) :=
      (Continuous.integrable_of_hasCompactSupport (hG w).continuous
        (chartRatioProductMultiplier_hasCompactSupport D hj z ξ u w)).norm
    have hBaseInt : Integrable (fun q => ‖chartOldUnitMultiplier j z w q‖) :=
      (Continuous.integrable_of_hasCompactSupport
        (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w).continuous
        (chartOldUnitMultiplier_hasCompactSupport D hj z w)).norm
    have h := integral_mono (hInt w) (hBaseInt.const_mul 4) hle
    rw [integral_const_mul] at h
    refine (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (chartOldUnitMultiplier_mass_le D hj hz w)
        (by norm_num))) (by positivity)).trans ?_
    dsimp [b, N, M, s]
    nlinarith only [hs.le]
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
  let S : JetKernelTreeShellControl (chartRatioProductPairing j z ξ u) κ s c₁ cΓ := by
    refine {
      gramSpace := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] MeasureTheory.Lp ℂ 2 μ
      normedGroup := inferInstance
      innerSpace := inferInstance
      left := L
      right := R
      kappa_nonneg := hκ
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
        rw [if_pos h, if_pos h, one_mul]
        have hp := (chartFolded_density_inner G V w (hzero w) l.1.2 m.1.2 l.2 m.2
          (hL (jetBlackLabel w, l.1.2) l.2) (hR (jetWhiteLabel w, m.1.2) m.2)).symm
        rw [← hl, ← hm] at hp
        exact hp
      · simp [chartRatioProductPairing, jetKernelOneStepShellPairingData,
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
  refine ⟨S, ?_⟩
  constructor
  · intro l x y
    change ‖L (l, x) - L (l, y)‖ ≤ (M * s) * ‖jetShellSite x - jetShellSite y‖ * ‖L (l, y)‖
    dsimp only [L]
    rw [← TensorProduct.tmul_sub, TensorProduct.norm_tmul, TensorProduct.norm_tmul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let p (v : Position) (q : ℝ × ℝ) :=
      conj (jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite v))
    let f (q : ℝ × ℝ) := conj (jetLegMultiplier l.1 l.2 q) *
      infraredGramLeft (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)
    have he (v : Position) : (fun q => p v q * f q) = adaptedShellJetLeftDensity G l v := by
      funext q
      simp [p, f, adaptedShellJetLeftDensity, adaptedShellJetLeftCoefficient, mul_assoc]
    have hLp (v : Position) : MemLp (fun q => p v q * f q) 2 μ := he v ▸ hL l v
    have hTo (v : Position) := MemLp.toLp_congr (hLp v) (hL l v) (Filter.EventuallyEq.of_eq (he v))
    rw [← hTo x, ← hTo y]
    apply adaptedShellLp_sub_le (hLp x) (hLp y)
    · filter_upwards [ae_restrict_mem hV] with q hq
      obtain ⟨w, hw⟩ := hcover q hq
      simp only [p, ← map_sub, Complex.norm_conj]
      exact chartCellPhase_sub_le_of_active D hj z w l.1 x y _ (by simpa using hw)
    · intro q
      simp only [p, Complex.norm_conj, jetShellPhase_norm l]
  · intro l x y
    change ‖R (l, x) - R (l, y)‖ ≤ (M * s) * ‖jetShellSite x - jetShellSite y‖ * ‖R (l, y)‖
    dsimp only [R]
    rw [← TensorProduct.tmul_sub, TensorProduct.norm_tmul, TensorProduct.norm_tmul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let p (v : Position) (q : ℝ × ℝ) :=
      jetShellPhase l.1 (Complex.equivRealProd.symm q) (jetShellSite v)
    let f (q : ℝ × ℝ) := jetLegMultiplier l.1 l.2 q *
      infraredGramRight (adaptedShellGramSymbol G (infraredLabelFlavor l.1) q)
    have he (v : Position) : (fun q => p v q * f q) = adaptedShellJetRightDensity G l v := by
      funext q
      simp [p, f, adaptedShellJetRightDensity, adaptedShellJetRightCoefficient, mul_assoc]
    have hLp (v : Position) : MemLp (fun q => p v q * f q) 2 μ := he v ▸ hR l v
    have hTo (v : Position) := MemLp.toLp_congr (hLp v) (hR l v) (Filter.EventuallyEq.of_eq (he v))
    rw [← hTo x, ← hTo y]
    apply adaptedShellLp_sub_le (hLp x) (hLp y)
    · filter_upwards [ae_restrict_mem hV] with q hq
      obtain ⟨w, hw⟩ := hcover q hq
      exact chartCellPhase_sub_le_of_active D hj z w l.1 x y _ (by simpa using hw)
    · exact jetShellPhase_norm l y

end TiltedIsing.Impl.Reference.GMT17Native
