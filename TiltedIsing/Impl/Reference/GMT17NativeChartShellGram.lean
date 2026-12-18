-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import all TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import Mathlib.Tactic

/-! # Folded spectral Gram realization on its actual support

The measure is restricted to the union of the two folded supports,
which lets the same L² vectors supply norm and displacement bounds.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace TensorProduct

/-- Actual old-unit folded pairing built from its Fourier density. -/
noncomputable def chartOldUnitPairingData (j : ℕ) (z : ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  jetKernelOneStepShellPairingData chartCellFermi
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (chartOldUnitMultiplier j z w)))

private theorem chartJetLegMultiplier_norm_le (α : Fin 4) (m : JetMultiIndex)
    (q : ℝ × ℝ) (R : ℝ) (hq : momentumNorm q ≤ R) :
    ‖jetLegMultiplier α m q‖ ≤ R ^ m.order := by
  have hsign : ‖jetLabelSign α‖ = 1 := by unfold jetLabelSign; split_ifs <;> norm_num
  have hcoord (a : Fin 2) : |jetMomentumCoordinate q a| ≤ momentumNorm q := by
    have h := momentumProductNorm_le q
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
    fin_cases a
    · exact h.1
    · exact h.2
  unfold jetLegMultiplier
  rw [norm_prod, JetMultiIndex.order, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_mul, hsign, one_mul,
    Real.norm_eq_abs]
  exact (hcoord a).trans hq

private theorem chartOldUnitMultiplier_hasCompactSupport (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z : ℂ) (w : Fin 2) :
    HasCompactSupport (chartOldUnitMultiplier j z w) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (chartInnerLineRadius D * infraredScale D j))
  intro q hq
  have hactive : chartCellMultiplier j z w q ≠ 0 := by
    intro he
    exact hq (by simp [chartOldUnitMultiplier, he])
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (momentumProductNorm_le q).trans
  exact (chartCellMultiplier_inner_radius_of_ne_zero D hj z w hactive).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_pos D.dStar.property (by positivity)).le)

private theorem chartFolded_density_inner (G : Fin 2 → ℝ × ℝ → ℂ)
    (V : Set (ℝ × ℝ)) (w : Fin 2)
    (hzero : ∀ q ∉ V, G w q = 0) (l m : JetMultiIndex) (x y : Position)
    (hl : MemLp (adaptedShellJetLeftDensity G (jetBlackLabel w, l) x) 2 (volume.restrict V))
    (hm : MemLp (adaptedShellJetRightDensity G (jetWhiteLabel w, m) y) 2 (volume.restrict V)) :
    ⟪hl.toLp _, hm.toLp _⟫_ℂ =
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) l m w (x - y) := by
  have heL : adaptedShellJetLeftDensity G (jetBlackLabel w, l) x =
      fun q => adaptedShellJetLeftCoefficient (jetBlackLabel w, l) x q *
        infraredGramLeft (adaptedShellGramSymbol G w q) := by
    funext q
    unfold adaptedShellJetLeftDensity
    rw [show infraredLabelFlavor (jetBlackLabel w, l).1 = w from infraredLabelFlavor_jetBlackLabel w]
  have heR : adaptedShellJetRightDensity G (jetWhiteLabel w, m) y =
      fun q => adaptedShellJetRightCoefficient (jetWhiteLabel w, m) y q *
        infraredGramRight (adaptedShellGramSymbol G w q) := by
    funext q
    unfold adaptedShellJetRightDensity
    rw [show infraredLabelFlavor (jetWhiteLabel w, m).1 = w from infraredLabelFlavor_jetWhiteLabel w]
  have hl' := heL ▸ hl
  have hm' := heR ▸ hm
  have hL : hl.toLp _ = hl'.toLp _ := by
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq heL
  have hR : hm.toLp _ = hm'.toLp _ := by
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq heR
  rw [hL, hR, adaptedShellJetLp_inner hl' hm' infraredGramFactor_inner]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by simp [adaptedShellGramSymbol, hzero q hq])]
  let f (q : ℝ × ℝ) :=
    jetShellPhase (jetBlackLabel w) (Complex.equivRealProd.symm q) (jetShellSite (x - y)) *
      (jetLegMultiplier (jetBlackLabel w) l q * jetLegMultiplier (jetWhiteLabel w) m q *
        jetShellInverseDensity 1 (G w) (Complex.equivRealProd.symm q))
  calc
    _ = ∫ q, f q := by
      apply integral_congr_ae
      filter_upwards [] with q
      unfold f
      rw [← jetShellPhase_black_white w (Complex.equivRealProd.symm q) x y]
      have hq : ((Complex.equivRealProd.symm q).re, (Complex.equivRealProd.symm q).im) = q := by
        apply Prod.ext <;> simp [Complex.equivRealProd_symm_apply]
      simp only [adaptedShellJetLeftCoefficient, adaptedShellJetRightCoefficient,
        adaptedShellGramSymbol, jetShellInverseDensity, hq, one_mul, Complex.star_def,
        map_mul, Complex.conj_conj]
      ring
    _ = _ := by
      unfold jetShellMultiplierJets
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' f]
      apply integral_congr_ae
      filter_upwards [] with q
      simp only [f, Complex.measurableEquivRealProd_apply]
      congr 2 <;> apply Complex.ext <;> simp [Complex.equivRealProd_symm_apply]

private theorem chartFolded_density_memLp (G : Fin 2 → ℝ × ℝ → ℂ) (l : JetLeg) (x : Position)
    (μ : Measure (ℝ × ℝ)) (R : ℝ)
    (hm : Integrable (adaptedShellGramSymbol G (infraredLabelFlavor l.1)) μ)
    (hs : ∀ᵐ q ∂μ, momentumNorm q ≤ R) :
    MemLp (adaptedShellJetLeftDensity G l x) 2 μ ∧
      MemLp (adaptedShellJetRightDensity G l x) 2 μ := by
  have hright : Continuous (adaptedShellJetRightCoefficient l x) :=
    (jetShellPhase_continuous l x).mul (jetLegMultiplier_contDiff l.1 l.2).continuous
  have hleft : Continuous (adaptedShellJetLeftCoefficient l x) :=
    (continuous_star.comp (jetShellPhase_continuous l x)).mul
      (continuous_star.comp (jetLegMultiplier_contDiff l.1 l.2).continuous)
  have hcoeff : ∀ᵐ q ∂μ, ‖adaptedShellJetLeftCoefficient l x q‖ ≤ R ^ l.2.order ∧
      ‖adaptedShellJetRightCoefficient l x q‖ ≤ R ^ l.2.order := by
    filter_upwards [hs] with q hq
    simp only [adaptedShellJetLeftCoefficient, adaptedShellJetRightCoefficient,
      norm_mul, Complex.norm_conj, jetShellPhase_norm, one_mul]
    exact ⟨chartJetLegMultiplier_norm_le _ _ _ _ hq, chartJetLegMultiplier_norm_le _ _ _ _ hq⟩
  obtain ⟨hL, hR⟩ := infraredGramFactor_memLp hm
  exact ⟨(memLp_top_of_bound hleft.aestronglyMeasurable _ (hcoeff.mono fun _ => And.left)).mul hL,
    (memLp_top_of_bound hright.aestronglyMeasurable _ (hcoeff.mono fun _ => And.right)).mul hR⟩

/-- With weighted estimates on the actual line, the folded Gram vectors
give the primitive shell and its spectral displacement bound. The Gram
budget below is uniform in the depth and incoming ratio. -/
theorem chartOldUnitPairing_treeControl_of_line (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    {κ c₁ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 < c₁)
    (hline : ∀ l m : JetLeg,
      let s := infraredScale D j
      let F (x : Position) := ‖(chartOldUnitPairingData j z).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s) :
    let s := infraredScale D j
    let M := chartInnerLineRadius D
    let cΓ := (1 + ((2 * Real.pi) ^ 2)⁻¹ * (3 * D.dStar.val *
      (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)) * M ^ 4
    ∃ S : JetKernelTreeShellControl (chartOldUnitPairingData j z) κ s c₁ cΓ,
      S.HasDisplacementBound (M * s) := by
  intro s M cΓ
  let G := chartOldUnitMultiplier j z
  let V := Function.support (G 0) ∪ Function.support (G 1)
  let μ := volume.restrict V
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let b := 1 + N * (3 * D.dStar.val * (volume (Metric.closedBall (0 : ℝ × ℝ) M)).toReal)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hM : 1 ≤ M := le_max_left _ _
  have hb : 0 < b := by
    have h := D.dStar.property
    dsimp [b, N]
    positivity
  have hΓ : 0 < cΓ := mul_pos hb (pow_pos (zero_lt_one.trans_le hM) _)
  have hG (w : Fin 2) := chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w
  have hV : MeasurableSet V :=
    (isOpen_ne_fun (hG 0).continuous continuous_const).measurableSet.union
      (isOpen_ne_fun (hG 1).continuous continuous_const).measurableSet
  have hcover (u : ℝ × ℝ) (hu : u ∈ V) :
      ∃ w, chartCellMultiplier j z w u ≠ 0 := by
    rcases hu with h | h
    · refine ⟨0, fun hzero => h ?_⟩
      simp [G, chartOldUnitMultiplier, hzero]
    · refine ⟨1, fun hzero => h ?_⟩
      simp [G, chartOldUnitMultiplier, hzero]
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
    · exact (chartOldUnitMultiplier_hasCompactSupport D hj z w).mul_left
  have hmass (w : Fin 2) : (∫ q, ‖adaptedShellGramSymbol G w q‖ ∂μ) ≤ b * s := by
    rw [show (fun q => ‖adaptedShellGramSymbol G w q‖) = fun q => N * ‖G w q‖ by
      funext q
      simp [adaptedShellGramSymbol, N, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹)]]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by simp [hzero w q hq])]
    refine (mul_le_mul_of_nonneg_left (chartOldUnitMultiplier_mass_le D hj hz w) (by positivity)).trans ?_
    dsimp [b, G, s, M]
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
  let S : JetKernelTreeShellControl (chartOldUnitPairingData j z) κ s c₁ cΓ := by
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
