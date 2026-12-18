-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineShell
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import Mathlib.Tactic

/-! # The actual native ratio tangent and signed quadratic error -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory
open scoped BigOperators InnerProductSpace

private noncomputable def chartFourierPairing (G : Fin 2 → ℝ × ℝ → ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  jetKernelOneStepShellPairingData chartCellFermi
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (G w)))

private theorem chartFourierPairing_perturb
    (F G : Fin 2 → ℝ × ℝ → ℂ) (c : ℂ)
    (hF : ∀ w, Continuous (F w)) (hG : ∀ w, Continuous (G w))
    (hFc : ∀ w, HasCompactSupport (F w)) (hGc : ∀ w, HasCompactSupport (G w)) :
    (chartFourierPairing F).perturb (chartFourierPairing G) c =
      chartFourierPairing (fun w q => F w q + c * G w q) := by
  apply pairing_ext
  funext l m
  obtain ⟨l, x⟩ := l
  obtain ⟨m, y⟩ := m
  let w := infraredLabelFlavor l.1
  change jetKernelOneStepShellPairing _ (l, x) (m, y) +
    c * jetKernelOneStepShellPairing _ (l, x) (m, y) =
      jetKernelOneStepShellPairing _ (l, x) (m, y)
  unfold jetKernelOneStepShellPairing
  split_ifs
  · let e := Complex.equivRealProdCLM.toHomeomorph
    let φ (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite (x - y)) *
      (jetLegMultiplier (jetBlackLabel w) l.2 (q.re, q.im) *
       jetLegMultiplier (jetWhiteLabel w) m.2 (q.re, q.im))
    let A (H : Fin 2 → ℝ × ℝ → ℂ) (q : ℂ) := φ q * jetShellInverseDensity 1 (H w) q
    have hInt (H : Fin 2 → ℝ × ℝ → ℂ)
        (hH : Continuous (H w)) (hHc : HasCompactSupport (H w)) : Integrable (A H) := by
      have hp : Continuous (fun q : ℂ =>
          jetShellPhase (jetBlackLabel w) q (jetShellSite (x - y))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))))
      have hφ : Continuous φ :=
        hp.mul
          (((jetLegMultiplier_contDiff _ _).continuous.comp e.continuous).mul
            ((jetLegMultiplier_contDiff _ _).continuous.comp e.continuous))
      apply Continuous.integrable_of_hasCompactSupport
      · exact hφ.mul (continuous_const.mul (hH.comp e.continuous))
      · exact ((hHc.comp_homeomorph e).mul_left).mul_left
    have hFourier (H : Fin 2 → ℝ × ℝ → ℂ) :
        jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (H w)) l.2 m.2 w (x - y) =
          ∫ q, A H q := by
      unfold jetShellMultiplierJets
      apply integral_congr_ae
      filter_upwards [] with q
      dsimp only [A, φ]
      ring
    dsimp only
    rw [hFourier, hFourier, hFourier, ← integral_const_mul,
      ← integral_add (hInt F (hF _) (hFc _)) ((hInt G (hG _) (hGc _)).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [A, jetShellInverseDensity]
    ring
  · simp

/-- The signed old-unit secant changes only the incoming ratio in the
folded multiplier, keeping the Fourier phases and selected legs fixed. -/
theorem chartOldUnitPairing_eq_perturb_ratioProduct (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) :
    chartOldUnitPairingData j ξ =
      (chartOldUnitPairingData j z).perturb (chartRatioProductPairing j z ξ none) (z - ξ) := by
  change chartFourierPairing (chartOldUnitMultiplier j ξ) =
    (chartFourierPairing (chartOldUnitMultiplier j z)).perturb
      (chartFourierPairing (chartRatioProductMultiplier j z ξ none)) (z - ξ)
  rw [chartFourierPairing_perturb _ _ _
    (fun w => (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w).continuous)
    (fun w => (chartRatioProductMultiplier_contDiff D hj (u := none) hz hξ (by simp) w).continuous)
    (chartOldUnitMultiplier_hasCompactSupport D hj z)
    (chartRatioProductMultiplier_hasCompactSupport D hj z ξ none)]
  congr 1
  funext w q
  have h := chartCellMultiplier_oldUnits_sub_eq (j := j) hξ hz w q
  dsimp only at h
  simp only [chartRatioProductMultiplier, chartRatioFactor, Option.elim_none, mul_one,
    chartOldUnitMultiplier]
  rw [show chartCellMultiplier j ξ w q * (1 + ξ)⁻¹ =
    chartCellMultiplier j z w q * (1 + z)⁻¹ +
      (chartCellMultiplier j ξ w q * (1 + ξ)⁻¹ - chartCellMultiplier j z w q * (1 + z)⁻¹)
      by ring, h]
  simp only [div_eq_mul_inv]
  ring

/-- The exact signed quadratic error of the old-unit ratio tangent.
The error itself is represented by a folded multiplier, including both
resolvent factors. -/
theorem chartOldUnitPairing_eq_perturb_tangent_and_quadratic (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hξ : ‖ξ‖ ≤ 1 / 2) :
    chartOldUnitPairingData j ξ =
      ((chartOldUnitPairingData j z).perturb (chartRatioProductPairing j z z none)
        (z - ξ)).perturb (chartRatioProductPairing j z ξ (some z)) ((ξ - z)^2) := by
  let F := chartOldUnitMultiplier j z
  let G := chartRatioProductMultiplier j z z none
  let K := chartRatioProductMultiplier j z ξ (some z)
  have hF (w : Fin 2) := (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w).continuous
  have hG (w : Fin 2) := (chartRatioProductMultiplier_contDiff D hj (u := none) hz hz (by simp) w).continuous
  have hK (w : Fin 2) := (chartRatioProductMultiplier_contDiff D hj (u := some z) hz hξ
    (by simpa using hz) w).continuous
  have hFc := chartOldUnitMultiplier_hasCompactSupport D hj z
  have hGc := chartRatioProductMultiplier_hasCompactSupport D hj z z none
  have hKc := chartRatioProductMultiplier_hasCompactSupport D hj z ξ (some z)
  rw [chartOldUnitPairing_eq_perturb_ratioProduct D hj hz hξ]
  change (chartFourierPairing F).perturb
      (chartFourierPairing (chartRatioProductMultiplier j z ξ none)) (z - ξ) =
    ((chartFourierPairing F).perturb (chartFourierPairing G) (z - ξ)).perturb
      (chartFourierPairing K) ((ξ - z)^2)
  rw [chartFourierPairing_perturb _ _ _ hF hG hFc hGc]
  rw [chartFourierPairing_perturb (fun w q => F w q + (z - ξ) * G w q) K ((ξ - z)^2)
    (fun w => (hF w).add (continuous_const.mul (hG w)))
    hK (fun w => (hFc w).add ((hGc w).mul_left)) hKc]
  rw [chartFourierPairing_perturb _ _ _ hF
    (fun w => (chartRatioProductMultiplier_contDiff D hj (u := none) hz hξ (by simp) w).continuous)
    hFc (chartRatioProductMultiplier_hasCompactSupport D hj z ξ none)]
  congr 1
  funext w q
  let χ : ℂ := cutoffLift j (-chartCellMomentum q)
  have hz₀ : 1 + z * χ ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (chartDressing_norm_lower hz j (-chartCellMomentum q)))
  have hξ₀ : 1 + ξ * χ ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (chartDressing_norm_lower hξ j (-chartCellMomentum q)))
  simp only [G, K, chartRatioProductMultiplier, Option.elim_none, Option.elim_some,
    mul_one, chartRatioFactor]
  change F w q + (z - ξ) * (F w q * (χ * (1 + ξ * χ)⁻¹)) =
    F w q + (z - ξ) * (F w q * (χ * (1 + z * χ)⁻¹)) +
      (ξ - z)^2 * (F w q * ((χ * (1 + ξ * χ)⁻¹) * (χ * (1 + z * χ)⁻¹)))
  field_simp
  <;> ring

/-- The derivative multiplier in the native old units has one cutoff
factor and a single additional incoming denominator. -/
noncomputable def chartOldUnitPairingTangent (j : ℕ) (z dz : ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  rescalePairing (chartRatioProductPairing j z z none) (-dz)

/-- Rescale a signed displaced covariance. The weighted line budget scales
by the norm of the coefficient and both vectors stay in the same space,
with their own displacement bounds. -/
noncomputable def chartRatio_rescaleSineControl {p} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ M : ℝ} (S : SineBranchShellControl g κ s c₁ cΓ M)
    (c : ℂ) {m : ℝ} (hm : 0 < m) (hc : ‖c‖ ≤ m) :
    SineBranchShellControl (rescalePairing g c) κ s (m * c₁) (m * cΓ) M := by
  let base := S.shell
  letI gramNorm := base.normedGroup
  letI gramInner := base.innerSpace
  let u := Real.sqrt m
  have hu : 0 < u := Real.sqrt_pos.mpr hm
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hsqrt : Real.sqrt (m * cΓ * s) = u * Real.sqrt (cΓ * s) := by
    rw [mul_assoc, Real.sqrt_mul hm.le]
  let T : JetKernelTreeShellControl (rescalePairing g c)
      (κ * Real.sqrt (Real.sqrt 2)) s (m * c₁) (m * cΓ) := by
    refine {
      gramSpace := base.gramSpace
      left := fun l => (u : ℂ) • base.left l
      right := fun l => ((u : ℂ)⁻¹ * c) • base.right l
      kappa_nonneg := base.kappa_nonneg
      scale_pos := base.scale_pos
      line_pos := mul_pos hm base.line_pos
      gram_pos := mul_pos hm base.gram_pos
      gram := ?_
      left_bound := ?_
      right_bound := ?_
      line_summable := ?_
      line_bound := ?_ }
    · intro l m
      change c * g.value l m = ⟪(u : ℂ) • base.left l, ((u : ℂ)⁻¹ * c) • base.right m⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← base.gram]
      simp only [← mul_assoc, mul_inv_cancel₀ huC, one_mul]
    · intro l
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, hsqrt, mul_assoc]
      exact mul_le_mul_of_nonneg_left (base.left_bound l) hu.le
    · intro l
      have hs : ‖(u : ℂ)⁻¹ * c‖ ≤ u := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
        calc
          _ ≤ u⁻¹ * m := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hu.le)
          _ = u := by
            rw [show m = u ^ 2 from (Real.sq_sqrt hm.le).symm]
            rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
      rw [norm_smul, hsqrt, mul_assoc]
      exact mul_le_mul hs (base.right_bound l) (norm_nonneg _) hu.le
    · intro l m
      simp only [rescalePairing, norm_mul, mul_assoc]
      exact (base.line_summable l m).mul_left ‖c‖
    · intro l n
      simp only [rescalePairing, norm_mul, mul_assoc, tsum_mul_left]
      calc
        _ ≤ ‖c‖ * (c₁ * s ^ (l.2.order + n.2.order) / s) :=
          mul_le_mul_of_nonneg_left (base.line_bound l n) (norm_nonneg c)
        _ ≤ m * (c₁ * s ^ (l.2.order + n.2.order) / s) :=
          mul_le_mul_of_nonneg_right hc (by positivity [base.line_pos, base.scale_pos])
        _ = _ := by ring
  refine ⟨T, S.radius, S.radius_nonneg, S.radius_le, ?_, ?_⟩
  · have h (a : ℂ) (v : JetLeg × Position → S.shell.gramSpace)
        (hv : ∀ (l : JetLeg) (x y : Position), ‖v (l, x) - v (l, y)‖ ≤
          S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖v (l, y)‖)
        (l : JetLeg) (x y : Position) :
          ‖a • v (l, x) - a • v (l, y)‖ ≤
          S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖a • v (l, y)‖ := by
      rw [← smul_sub, norm_smul, norm_smul]
      rw [mul_left_comm (S.radius * _) ‖a‖]
      exact mul_le_mul_of_nonneg_left (hv l x y) (norm_nonneg _)
    unfold JetKernelTreeShellControl.HasDisplacementBound
    dsimp only [T]
    exact ⟨h (Real.sqrt m : ℂ) S.shell.left S.displacement.1,
      h ((Real.sqrt m : ℂ)⁻¹ * c) S.shell.right S.displacement.2⟩
  · intro l n a b
    have he (x : Position) :
        sineWickCovariance (rescalePairing g c).value a b (l, x) (n, 0) =
          c * sineWickCovariance g.value a b (l, x) (n, 0) := by
      simp only [sineWickCovariance, rescalePairing, Fintype.sum_bool]
      ring
    simp only [he, norm_mul, mul_assoc, tsum_mul_left]
    have hS := S.lines l n a b
    refine ⟨hS.1.mul_left ‖c‖, ?_⟩
    have hS₀ : 0 ≤ (c₁ / s) * ((a.elim 1 (fun _ => S.radius)) * s ^ l.2.order) *
        ((b.elim 1 (fun _ => S.radius)) * s ^ n.2.order) := by
      cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] <;>
        positivity [S.shell.line_pos, S.shell.scale_pos, S.radius_nonneg]
    exact ((mul_le_mul_of_nonneg_left hS.2 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc hS₀)).trans_eq (by ring)

/-- The signed reverse correction is the two-resolvent pairing multiplied
by the squared change of the incoming ratio and the reverse coefficient. -/
theorem chartOldUnitPairing_reverseCorrection (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z ξ dz t c : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (hξ : ‖ξ‖ ≤ 1 / 2) (hm : ξ = z + t * dz) :
    rescalePairing ((chartOldUnitPairingData j ξ).perturb
      ((chartOldUnitPairingData j z).perturb (chartOldUnitPairingTangent j z dz) t) (-1))
      (-c⁻¹) =
    rescalePairing (chartRatioProductPairing j z ξ (some z)) (-c⁻¹ * (t * dz)^2) := by
  have h := chartOldUnitPairing_eq_perturb_tangent_and_quadratic D hj hz hξ
  apply pairing_ext
  funext l m
  conv_lhs => rw [h]
  simp only [JetKernelOneStepPairingData.perturb, chartOldUnitPairingTangent, rescalePairing]
  rw [hm]
  ring

/-- Uniform whole-shell controls for the displaced native tangent and for
its reverse correction. The tangent budget depends only on the ratio
direction at this shell. -/
theorem chartOldUnitPairing_tangent_and_reverseControls (D : InfraredShellData) :
    ∃ c₁ cΓ κ₀ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 →
      ∀ (dz : ℂ) (η : ℝ), 0 < η → ‖dz‖ ≤ η →
      Nonempty (SineBranchShellControl (chartOldUnitPairingTangent j z dz)
        κ (infraredScale D j) (η * c₁) (η * cΓ) (chartInnerLineRadius D)) ∧
      ∀ {t c : ℂ}, ‖z + t * dz‖ ≤ 1 / 2 → 0 < ‖c‖ → ‖t * dz‖ ^ 2 ≤ ‖c‖ →
        Nonempty (SineBranchShellControl
          (rescalePairing ((chartOldUnitPairingData j (z + t * dz)).perturb
            ((chartOldUnitPairingData j z).perturb (chartOldUnitPairingTangent j z dz) t) (-1))
            (-c⁻¹))
          κ (infraredScale D j) c₁ cΓ (chartInnerLineRadius D)) := by
  obtain ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, h⟩ := chartRatioProduct_sineBranchShellControl D
  refine ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, ?_⟩
  intro κ hκ hκcap j hj z hz dz η hη hdz
  obtain ⟨T⟩ := h hκ hκcap hj (z := z) (ξ := z) (extra := none) hz hz (by simp)
  refine ⟨⟨chartRatio_rescaleSineControl T (-dz) hη (by simpa using hdz)⟩, ?_⟩
  intro t c ht hc hSize
  rw [chartOldUnitPairing_reverseCorrection D hj hz ht rfl]
  obtain ⟨S⟩ := h hκ hκcap hj (z := z) (ξ := z + t * dz) (extra := some z)
    hz ht (by simpa using hz)
  have hCoeff : ‖-c⁻¹ * (t * dz)^2‖ ≤ 1 := by
    rw [norm_mul, norm_neg, norm_inv, norm_pow, ← div_eq_inv_mul]
    exact (div_le_one hc).mpr hSize
  simpa only [one_mul] using
    (show Nonempty (SineBranchShellControl _ _ _ (1 * c₁) (1 * cΓ) _) from
      ⟨chartRatio_rescaleSineControl S _ one_pos hCoeff⟩)

/-- The secant control pays the difference of the two incoming ratios at
the same shell. One realization supplies both displaced Gram vectors. -/
theorem chartOldUnitPairing_secantControl (D : InfraredShellData) :
    ∃ c₁ cΓ κ₀ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧
      ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {z ξ : ℂ}, ‖z‖ ≤ 1 / 2 → ‖ξ‖ ≤ 1 / 2 →
      ∀ η : ℝ, 0 < η → ‖ξ - z‖ ≤ η →
      Nonempty (SineBranchShellControl
        ((chartOldUnitPairingData j ξ).perturb (chartOldUnitPairingData j z) (-1))
        κ (infraredScale D j) (η * c₁) (η * cΓ) (chartInnerLineRadius D)) := by
  obtain ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, h⟩ := chartRatioProduct_sineBranchShellControl D
  refine ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, ?_⟩
  intro κ hκ hκcap j hj z ξ hz hξ η hη hΔ
  obtain ⟨S⟩ := h hκ hκcap hj (z := z) (ξ := ξ) (extra := none) hz hξ (by simp)
  have he : (chartOldUnitPairingData j ξ).perturb (chartOldUnitPairingData j z) (-1) =
      rescalePairing (chartRatioProductPairing j z ξ none) (z - ξ) := by
    apply pairing_ext
    funext l m
    conv_lhs => rw [chartOldUnitPairing_eq_perturb_ratioProduct D hj hz hξ]
    simp only [JetKernelOneStepPairingData.perturb, rescalePairing]
    ring
  rw [he]
  exact ⟨chartRatio_rescaleSineControl S _ hη (by simpa [norm_sub_rev] using hΔ)⟩

end TiltedIsing.Impl.Reference.GMT17Native
