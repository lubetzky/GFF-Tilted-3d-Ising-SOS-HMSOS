-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSummation
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuarticActivity
import Mathlib.Tactic

/-! # The one-shell carry and contracted remainder in the same norm -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The engineering scale is a product of field factors and one inverse area. -/
theorem taylorJetDiameterPhysicalActivity_eq_pinned (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ Y g =
      ENNReal.ofReal ((((2 : ℝ)^k)⁻¹ ^ 2)⁻¹) *
        pinnedWeightedActivity ρ (taylorJetDiameterWeight L N k κ)
          (siteScaleBy (taylorJetGeneratorScale N k) Y) g := by
  classical
  unfold taylorJetDiameterPhysicalActivity
  rw [rootedJetActivity_eq_scaled (by positivity)]
  congr 1
  unfold pinnedWeightedActivity
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hg : g ∈ S
  · rw [ite_eq_left hg, ite_eq_left hg, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    rfl
  · simp [hg]

private theorem diameterWeight_mono (L : ℝ) (N k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (S T : Finset (Fin (2 * taylorJetDim N))) (hST : S ⊆ T) :
    taylorJetDiameterWeight L N k κ S ≤ taylorJetDiameterWeight L N k κ T := by
  unfold taylorJetDiameterWeight
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hST))
      (T.image (taylorJetPosition L N k)).finite_toSet.isBounded)) hκ))

/-- The contracted order-one term has a uniformly small multiplier
when the valence reserve admits a large covariance dilation. -/
theorem taylorJetDiameterPhysicalActivity_contraction_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) (N k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2)
    {κ σ ρ : ℝ} (hκ : 0 ≤ κ) (hσ : 1 ≤ σ) (hρ : 1 ≤ 7 * ρ / 8)
    (hR : 7 * ρ / 8 + max 1 (σ *
      (Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4)) ≤ ρ)
    (Y : Algebra (taylorJetDim N))
    (he : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card)
    (g : Fin (2 * taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) (siteLogCoefficient C Y 1 - Y) g ≤
      ENNReal.ofReal (σ ^ 2)⁻¹ * taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  dsimp only
  rw [taylorJetDiameterPhysicalActivity_eq_pinned, taylorJetDiameterPhysicalActivity_eq_pinned,
    map_sub, ← P.siteLogCoefficient_normalizedTaylorJet c0]
  have hW : ∀ S, (monomialBasis (taylorJetDim N)).repr
      (siteScaleBy (taylorJetGeneratorScale N k) Y) S ≠ 0 → Even S.card := by
    intro S h
    apply he S
    intro hzero
    apply h
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, Module.Basis.coord_apply, hzero, mul_zero]
  rw [mul_left_comm (ENNReal.ofReal (σ ^ 2)⁻¹)]
  apply mul_le_mul' le_rfl
  exact (pinnedWeightedActivity_one_sub_sum_le (P.normalizedTaylorJetCov c0 L N k z)
      (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
      (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
      (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
      (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
      hσ hρ hR _ (fun V S _ hVS => diameterWeight_mono L N k hκ V S hVS) _ hW g)

/-- The rooted absolute diameter activity is subadditive. -/
theorem taylorJetDiameterPhysicalActivity_add_le (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (Y Z : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (Y + Z) g ≤
      taylorJetDiameterPhysicalActivity L N k κ ρ Y g +
        taylorJetDiameterPhysicalActivity L N k κ ρ Z g := by
  classical
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  simp only [map_add, Finsupp.add_apply]
  let w := ((2 : ℝ)^k)⁻¹ ^ ((S.card : ℝ) / 2 - 2) *
    ((2 : ℝ)^k)⁻¹ ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let y := (monomialBasis (taylorJetDim N)).repr Y S
  let z := (monomialBasis (taylorJetDim N)).repr Z S
  let s := ENNReal.ofReal (ρ ^ S.card) * taylorJetDiameterWeight L N k κ S
  change ENNReal.ofReal (‖y + z‖ * w) * s ≤
    ENNReal.ofReal (‖y‖ * w) * s + ENNReal.ofReal (‖z‖ * w) * s
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hw)
    (mul_nonneg (norm_nonneg _) hw), ← add_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_add_le _ _) hw)) le_rfl

/-- A polynomial already in the irrelevant sectors has the exact
linear carry. The contracted linear term and any separately bounded
higher-order tail pass through the full Taylor trim. The constants for
this step can be chosen so the combined linear coefficient is below one. -/
theorem taylorJetDiameterPhysicalActivity_step_le_of_tail (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ q B ρmin : ℝ, 0 < q ∧ q < 1 ∧ 0 < B ∧ 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        (L / (2 : ℝ)^(k+1)) / N ≤ H → ∀ z : ℂ, ‖z‖ ≤ 1/2 →
        ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 → ∀ (V Y T : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
          Even S.card ∧ 2 ≤ S.card ∧ TiltedIsing.Impl.RG.shortMemoryLocalizationGain S.card ≤
            ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        ∀ δ α β : ℝ, 0 ≤ δ → 0 ≤ α → 0 ≤ β →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal δ) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal α) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) T g ≤ ENNReal.ofReal β) →
        ∀ g,
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (siteRescaleEven ζ⁻¹ (taylorTrimLinear c0 L k false (V + (siteLogCoefficient C Y 1 - Y + T)))) g ≤
            ENNReal.ofReal (q * δ + (1 - q) / 2 * α + B * β) := by
  obtain ⟨κmax, hκmax, htrim⟩ := taylorJetDiameterPhysicalActivity_trim_le c0 hc H hH
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨B, hB, htrim⟩ := htrim κ hκ
  let q : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let σ := max 1 (Real.sqrt (2 * B / (1 - q)))
  have hσ : 1 ≤ σ := le_max_left _ _
  have hbound : B * (σ^2)⁻¹ ≤ (1 - q) / 2 := by
    have hsq : 2 * B / (1 - q) ≤ σ^2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * B / (1-q))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h := (div_le_iff₀ (by linarith : 0 < 1-q)).mp hsq
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < σ^2)]
    nlinarith only [h]
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := 16 * max 1 (σ * γ)
  have hρmin : 1 ≤ ρmin := by dsimp [ρmin]; linarith [le_max_left 1 (σ * γ)]
  refine ⟨q, B, ρmin, hq, hq1, hB, hρmin, ?_⟩
  intro ρ hρ k L hL N hN hm z hz ζ hζ V Y T hV hYe δ α β hδ hα hβ hVm hYm hTm g
  dsimp only
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let U := siteLogCoefficient C Y 1 - Y
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hρ' : 0 ≤ ρ := zero_le_one.trans (hρmin.trans hρ)
  have h7 : 1 ≤ 7 * ρ / 8 := by dsimp [ρmin] at hρ; linarith [le_max_left 1 (σ*γ)]
  have hR : 7 * ρ / 8 + max 1 (σ * γ) ≤ ρ := by dsimp [ρmin] at hρ; linarith [le_max_left 1 (σ*γ)]
  have hUm (p : Fin (2 * taylorJetDim N)) :
      taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) U p ≤ ENNReal.ofReal ((σ^2)⁻¹ * α) := by
    have hh := taylorJetDiameterPhysicalActivity_contraction_le P c0 hc hL' N k hz hκ.1.le hσ h7 hR Y hYe p
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hh.trans (mul_le_mul' le_rfl (hYm p))
  have hCU : taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (taylorTrimLinear c0 L k false U)) g ≤
        ENNReal.ofReal ((1-q)/2 * α) := by
    refine (htrim k hL hN hm hρ' ζ hζ U _ (by positivity) hUm g).trans ?_
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound hα)
  have hCV := taylorJetDiameterPhysicalActivity_carry_le_of_support (ρ := ρ) hL' N k hκ.1.le ζ hζ V hV g
  have hCT := htrim k hL hN hm hρ' ζ hζ T β hβ hTm g
  change taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
    (siteRescaleEven ζ⁻¹ (taylorTrimLinear c0 L k false (V + (U + T)))) g ≤ _
  simp only [map_add, taylorTrimLinear_eq_self_of_irrelevant c0 L k V hV]
  apply (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
  refine (add_le_add (hCV.trans (mul_le_mul' le_rfl (hVm g)))
    ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans (add_le_add hCU hCT))).trans ?_
  rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]

end TiltedIsing.Impl.Reference.GMT20Parameters
