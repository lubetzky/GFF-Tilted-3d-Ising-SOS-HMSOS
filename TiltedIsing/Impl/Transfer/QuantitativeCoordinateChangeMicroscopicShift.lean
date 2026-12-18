-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeL2Field
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolume

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# L² test pairings for the microscopic translation estimate

The source field `X_k(F)` in §6.1 [`sec:quantitative-coordinate-change`], is represented as a Bochner
integral with values in `Lp ℝ 2 L.measure`. This module starts the translation estimate under
`HmsosDiagonalHeightSecondMoment`, an expanded form of the moment hypothesis of
Proposition 6.6 [`prop:physical-height-transfer`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter
open TiltedIsing.Impl.Lozenge
open scoped ContDiff ENNReal NNReal Topology

/-- The `L²`-valued integrand for the source pairing `X_k(F)`. -/
noncomputable def coordinateChangeTestPairingIntegrand
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ)
    (t : DiagonalPoint) : Lp ℝ 2 L.measure :=
  F (coordinateChangeRescale k t) • coordinateChangeG_L2 L t

/-- The continuum source field pairing `X_k(F)` as an `L²` random variable. -/
noncomputable def coordinateChangeTestPairingL2
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ) :
    Lp ℝ 2 L.measure :=
  k⁻¹ ^ 2 • ∫ t, coordinateChangeTestPairingIntegrand L F k t

private theorem coordinateLength_le_two_norm (t : DiagonalPoint) :
    coordinateLength t ≤ 2 * ‖t‖ := by
  rcases t with ⟨x, y⟩
  simp only [coordinateLength, Prod.norm_def, Real.norm_eq_abs]
  calc
    |x| + |y| ≤ max |x| |y| + max |x| |y| :=
      add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * max |x| |y| := by ring

/-- The `L²`-valued diagonal height depends continuously on its real coordinate. -/
theorem coordinateChangeG_L2_continuous (L : StationaryErgodicLozengeLaw) :
    Continuous (coordinateChangeG_L2 L) := by
  let C : ℝ := 15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K : ℝ := 2 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLip : LipschitzWith (Real.toNNReal K) (coordinateChangeG_L2 L) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖coordinateChangeG_L2 L t - coordinateChangeG_L2 L s‖ ≤
          C * coordinateLength (t - s) := by
            simpa [C] using coordinateChangeG_L2_lipschitz L t s
      _ ≤ C * (2 * ‖t - s‖) :=
            mul_le_mul_of_nonneg_left (coordinateLength_le_two_norm (t - s)) hC
      _ = K * ‖t - s‖ := by dsimp [K]; ring
      _ = (Real.toNNReal K : ℝ) * dist t s := by
            simp [Real.toNNReal_of_nonneg hK, dist_eq_norm]
  exact hLip.continuous

private theorem coordinateChangeTestPairingIntegrand_continuous
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ)
    {C : ℝ≥0} (hF : LipschitzWith C F) :
    Continuous (coordinateChangeTestPairingIntegrand L F k) := by
  have hscale : Continuous (coordinateChangeRescale k) := by
    unfold coordinateChangeRescale
    fun_prop
  have htest : Continuous (fun t => F (coordinateChangeRescale k t)) :=
    hF.continuous.comp hscale
  exact htest.smul (coordinateChangeG_L2_continuous L)

private theorem coordinateChangeTestPairingIntegrand_hasCompactSupport
    (F : DiagonalPoint → ℝ) (k : ℝ) (hk : k ≠ 0)
    (hcompact : HasCompactSupport F) :
    HasCompactSupport (fun t => F (coordinateChangeRescale k t)) := by
  have hscale : HasCompactSupport (fun t : DiagonalPoint => F (k⁻¹ • t)) := by
    exact hcompact.comp_homeomorph
      (Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk))
  convert hscale using 1
  funext t
  congr 1
  ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- Compact support of `F` and the deterministic `L²` Lipschitz field make the source pairing
integrable as an `L²`-valued integral. -/
theorem coordinateChangeTestPairingIntegrand_integrable
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hk : k ≠ 0) {C : ℝ≥0} (hF : LipschitzWith C F)
    (hcompact : HasCompactSupport F) :
    Integrable (coordinateChangeTestPairingIntegrand L F k) := by
  apply (coordinateChangeTestPairingIntegrand_continuous L F k hF).integrable_of_hasCompactSupport
  exact (coordinateChangeTestPairingIntegrand_hasCompactSupport F k hk hcompact).smul_right

/-- Translate a test by the rescaled diagonal displacement. -/
noncomputable def coordinateChangeTranslatedTest (F : DiagonalPoint → ℝ) (k : ℝ)
    (δ : DiagonalPoint) : DiagonalPoint → ℝ :=
  fun x => F (x - coordinateChangeRescale k δ)

private theorem coordinateChangeTranslatedTest_lipschitz
    (F : DiagonalPoint → ℝ) (k : ℝ) (δ : DiagonalPoint) {C : ℝ≥0}
    (hF : LipschitzWith C F) :
    LipschitzWith C (coordinateChangeTranslatedTest F k δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hF.dist_le_mul (x - coordinateChangeRescale k δ)
    (y - coordinateChangeRescale k δ)
  have hdist : dist (x - coordinateChangeRescale k δ)
      (y - coordinateChangeRescale k δ) = dist x y := by
    simp [dist_eq_norm, sub_sub_sub_cancel_right]
  rw [hdist] at h
  simpa [coordinateChangeTranslatedTest] using h

private theorem coordinateChangeTranslatedTest_hasCompactSupport
    (F : DiagonalPoint → ℝ) (k : ℝ) (δ : DiagonalPoint)
    (hcompact : HasCompactSupport F) :
    HasCompactSupport (coordinateChangeTranslatedTest F k δ) := by
  have h := hcompact.comp_homeomorph
    (Homeomorph.addRight (-(coordinateChangeRescale k δ)))
  change HasCompactSupport (fun x => F (x + -(coordinateChangeRescale k δ)))
  exact h

/-- The shifted source pairing is integrable under the same test hypotheses. -/
theorem coordinateChangeTranslatedTestPairingIntegrand_integrable
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ)
    (δ : DiagonalPoint) (hk : k ≠ 0) {C : ℝ≥0} (hF : LipschitzWith C F)
    (hcompact : HasCompactSupport F) :
    Integrable (coordinateChangeTestPairingIntegrand L
      (coordinateChangeTranslatedTest F k δ) k) := by
  apply (coordinateChangeTestPairingIntegrand_continuous L
      (coordinateChangeTranslatedTest F k δ) k
      (coordinateChangeTranslatedTest_lipschitz F k δ hF)).integrable_of_hasCompactSupport
  exact (coordinateChangeTestPairingIntegrand_hasCompactSupport
      (coordinateChangeTranslatedTest F k δ) k hk
      (coordinateChangeTranslatedTest_hasCompactSupport F k δ hcompact)).smul_right

private theorem coordinateChangeTestPairing_rescaled_integral_zero
    (F : DiagonalPoint → ℝ) (k : ℝ) (hk : 0 < k)
    (hzero : ∫ t, F t = 0) :
    ∫ t, F (coordinateChangeRescale k t) = 0 := by
  have hscale : ∀ t : DiagonalPoint,
      coordinateChangeRescale k t = k⁻¹ • t := by
    intro t
    ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [show (fun t : DiagonalPoint => F (coordinateChangeRescale k t)) =
      fun t => F (k⁻¹ • t) by funext t; rw [hscale]]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) F k⁻¹
    (hR := inv_nonneg.mpr hk.le)]
  simp [hzero]

private theorem coordinateChangeG_L2_norm_eq_sqrt_secondMoment
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    ‖coordinateChangeG_L2 L t‖ =
      Real.sqrt (coordinateChangeGSecondMoment L t) := by
  let hmem := coordinateChangeG_memLp L t
  have hformula := hmem.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
  have hnonneg : 0 ≤ coordinateChangeGSecondMoment L t := by
    unfold coordinateChangeGSecondMoment
    exact integral_nonneg fun _ => sq_nonneg _
  have hsecond :
      (∫ M, ‖quantitativeCoordinateChangeG L M t‖ ^ (2 : ℝ) ∂L.measure) =
        coordinateChangeGSecondMoment L t := by
    simp [coordinateChangeGSecondMoment, Real.norm_eq_abs, Real.rpow_natCast]
  have hreal :
      (∫ M, ‖quantitativeCoordinateChangeG L M t‖ ^ (2 : ℝ) ∂L.measure) ^
          ((2 : ℝ)⁻¹) =
        coordinateChangeGSecondMoment L t ^ (1 / 2 : ℝ) := by
    rw [hsecond]
    norm_num
  have hformula' :
      eLpNorm (fun M : PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M t) 2 L.measure =
          ENNReal.ofReal (coordinateChangeGSecondMoment L t ^ (1 / 2 : ℝ)) := by
    rw [hformula, show ENNReal.toReal (2 : ℝ≥0∞) = 2 by norm_num]
    congr 1
  rw [coordinateChangeG_L2, Lp.norm_toLp]
  rw [hformula']
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  rw [Real.sqrt_eq_rpow]

private theorem coordinateChangeTest_globalLipschitz
    (F : DiagonalPoint → ℝ) {D : ℝ≥0} (hF : LipschitzWith D F) :
    ∃ Dreal : ℝ, 0 ≤ Dreal ∧ ∀ x y, |F x - F y| ≤ Dreal * ‖x - y‖ := by
  let Dreal : ℝ := D
  refine ⟨Dreal, D.2, ?_⟩
  · intro x y
    have h := hF.dist_le_mul x y
    simpa [Dreal, dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using h

private theorem coordinateChangeTest_support_radius
    (F : DiagonalPoint → ℝ) (hcompact : HasCompactSupport F) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x, F x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R₁, hR₁⟩ := hcompact.exists_bound_of_continuousOn
    continuous_fst.continuousOn
  obtain ⟨R₂, hR₂⟩ := hcompact.exists_bound_of_continuousOn
    continuous_snd.continuousOn
  let R : ℝ := max (max R₁ R₂) 1
  refine ⟨R, le_max_right _ _, ?_⟩
  intro x hx
  have hts : x ∈ tsupport F := subset_closure (Function.mem_support.mpr hx)
  simp only [Prod.norm_def, Real.norm_eq_abs]
  apply max_le
  · exact (hR₁ x hts).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (hR₂ x hts).trans (le_trans (le_max_right _ _) (le_max_left _ _))

private def coordinateChangeBox (K : ℝ) : Set DiagonalPoint :=
  {t | ‖t‖ ≤ K}

private theorem coordinateChangeBox_eq_Icc (K : ℝ) :
    coordinateChangeBox K = Set.Icc (-K, -K) (K, K) := by
  ext t
  simp [coordinateChangeBox, Prod.norm_def, max_le, abs_le, Prod.le_def,
    and_assoc, and_left_comm, and_comm]

private theorem coordinateChangeBox_measure_real (K : ℝ) (hK : 0 ≤ K) :
    volume.real (coordinateChangeBox K) = 4 * K ^ 2 := by
  rw [coordinateChangeBox_eq_Icc, Set.Icc_prod_eq, Measure.volume_eq_prod]
  rw [measureReal_prod_prod]
  simp [Real.volume_Icc, hK]
  <;> ring

private theorem coordinateChangeBox_measure_lt_top (K : ℝ) :
    volume (coordinateChangeBox K) < (⊤ : ℝ≥0∞) := by
  rw [coordinateChangeBox_eq_Icc]
  exact isCompact_Icc.measure_lt_top

private theorem coordinateChangeRescale_eq_smul (k : ℝ) (t : DiagonalPoint) :
    coordinateChangeRescale k t = k⁻¹ • t := by
  ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, smul_eq_mul, mul_comm]

private theorem coordinateChangeRescale_norm (k : ℝ) (hk : 0 < k)
    (t : DiagonalPoint) :
    ‖coordinateChangeRescale k t‖ = ‖t‖ / k := by
  rw [coordinateChangeRescale_eq_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hk)]
  rw [div_eq_mul_inv]
  ring

/-- The scalar rate in the microscopic translation estimate tends to zero. -/
private theorem coordinateChange_sqrtLog_div_tendsto_zero :
    Tendsto (fun k : ℝ => Real.sqrt (Real.log (2 + k)) / k) atTop (𝓝 0) := by
  have hupper : ∀ᶠ k : ℝ in atTop,
      Real.sqrt (Real.log (2 + k)) / k ≤ Real.sqrt 2 * (Real.sqrt k)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
    have hkpos : 0 < k := by linarith
    have hlognonneg : 0 ≤ Real.log (2 + k) :=
      Real.log_nonneg (by linarith)
    have hlogle : Real.log (2 + k) ≤ 2 * k := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + k)
      linarith
    have hsqrt := Real.sqrt_le_sqrt hlogle
    have hsqrtmul : Real.sqrt (2 * k) = Real.sqrt 2 * Real.sqrt k := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have hsqrtpos : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
    calc
      Real.sqrt (Real.log (2 + k)) / k ≤ Real.sqrt (2 * k) / k :=
        div_le_div_of_nonneg_right hsqrt hkpos.le
      _ = Real.sqrt 2 * (Real.sqrt k)⁻¹ := by
        rw [hsqrtmul]
        have hsquare : Real.sqrt k * Real.sqrt k = k :=
          Real.mul_self_sqrt hkpos.le
        have hratio : Real.sqrt k / k = (Real.sqrt k)⁻¹ := by
          calc
            Real.sqrt k / k = Real.sqrt k / (Real.sqrt k * Real.sqrt k) := by
              rw [hsquare]
            _ = (Real.sqrt k)⁻¹ := by
              field_simp [ne_of_gt hsqrtpos]
        calc
          Real.sqrt 2 * Real.sqrt k / k =
              Real.sqrt 2 * (Real.sqrt k / k) := by ring
          _ = Real.sqrt 2 * (Real.sqrt k)⁻¹ := by rw [hratio]
  have hlim : Tendsto (fun k : ℝ => Real.sqrt 2 * (Real.sqrt k)⁻¹)
      atTop (𝓝 0) := by
    simpa [mul_comm] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_id)).const_mul (Real.sqrt 2)
  refine squeeze_zero' ?_ hupper hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact div_nonneg (Real.sqrt_nonneg _) hk.le

/-- Translating the matching in the `L²` pairing translates the rescaled test by the same
microscopic displacement. The zero-integral condition removes the additive height cocycle.
This is the Lean form of the step in the proof of Proposition 6.6 [`prop:physical-height-transfer`]
(§6.1 [`sec:quantitative-coordinate-change`]) that a lattice shift translates `X_k` by `z/k` modulo constants, by
the height cocycle. The quantitative bound built on it below is part of the Lean argument; the paper
argues qualitatively. -/
theorem coordinateChangeTestPairingL2_liftShift
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ) (k : ℝ)
    (z : HexCoord) (hk : 0 < k) {C : ℝ≥0} (hF : LipschitzWith C F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z)
        (coordinateChangeTestPairingL2 L F k) =
      coordinateChangeTestPairingL2 L
        (coordinateChangeTranslatedTest F k (diagonalPointOfHexCoord z)) k := by
  let d : DiagonalPoint := diagonalPointOfHexCoord z
  let hMP := coordinateChangeLiftShift_measurePreserving L z
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let S : Lp ℝ 2 L.measure →ₗᵢ[ℝ] Lp ℝ 2 L.measure :=
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (liftShift z) hMP
  have hInt := coordinateChangeTestPairingIntegrand_integrable L F k hk.ne'
    hF hcompact
  have hzero' := coordinateChangeTestPairing_rescaled_integral_zero F k hk hzero
  have hGshift (t : DiagonalPoint) :
      S (coordinateChangeG_L2 L t) =
        coordinateChangeG_L2 L (t + d) - coordinateChangeG_L2 L d := by
    change Lp.compMeasurePreserving (liftShift z) hMP
      (coordinateChangeG_L2 L t) = _
    simpa [d] using coordinateChangeG_L2_liftShift L t z
  have hIntShift := coordinateChangeTranslatedTestPairingIntegrand_integrable
    L F k d hk.ne' hF hcompact
  have htrans : MeasurePreserving
      (MeasurableEquiv.addLeft d : DiagonalPoint → DiagonalPoint) volume volume := by
    exact measurePreserving_add_left volume d
  have hQ : Integrable (fun t : DiagonalPoint =>
      coordinateChangeTestPairingIntegrand L
        (coordinateChangeTranslatedTest F k d) k t) := hIntShift
  have hI1 : Integrable (fun t : DiagonalPoint =>
      F (coordinateChangeRescale k t) • coordinateChangeG_L2 L (t + d)) := by
    have hcomp : Integrable
        (coordinateChangeTestPairingIntegrand L
          (coordinateChangeTranslatedTest F k d) k ∘
            (MeasurableEquiv.addLeft d : DiagonalPoint → DiagonalPoint)) :=
      htrans.integrable_comp_of_integrable hQ
    refine hcomp.congr ?_
    filter_upwards [] with t
    simp [coordinateChangeTestPairingIntegrand, coordinateChangeTranslatedTest,
      coordinateChangeRescale, sub_eq_add_neg]
    congr 1
    · congr 1
      ring
    · congr 1
      abel
  have hI2 : Integrable (fun t : DiagonalPoint =>
      F (coordinateChangeRescale k t) • coordinateChangeG_L2 L d) := by
    have htestCont : Continuous (fun t : DiagonalPoint => F (coordinateChangeRescale k t)) := by
      have hscale : Continuous (coordinateChangeRescale k) := by
        unfold coordinateChangeRescale
        fun_prop
      exact hF.continuous.comp hscale
    have htestCompact := coordinateChangeTestPairingIntegrand_hasCompactSupport F k hk.ne' hcompact
    exact (htestCont.smul continuous_const).integrable_of_hasCompactSupport
      htestCompact.smul_right
  have hchange :
      (∫ t, F (coordinateChangeRescale k t) • coordinateChangeG_L2 L (t + d)) =
        ∫ t, coordinateChangeTestPairingIntegrand L
          (coordinateChangeTranslatedTest F k d) k t := by
    let q := coordinateChangeTestPairingIntegrand L
      (coordinateChangeTranslatedTest F k d) k
    have hfun : (fun t : DiagonalPoint =>
        F (coordinateChangeRescale k t) • coordinateChangeG_L2 L (t + d)) =
      fun t => q ((MeasurableEquiv.addLeft d : DiagonalPoint ≃ᵐ DiagonalPoint) t) := by
      funext t
      simp [q, coordinateChangeTestPairingIntegrand, coordinateChangeTranslatedTest,
        coordinateChangeRescale, sub_eq_add_neg]
      congr 1
      · congr 1
        ring
      · abel
    rw [hfun]
    exact htrans.integral_comp' q
  have hidentity :
      Lp.compMeasurePreserving (liftShift z) hMP
          (coordinateChangeTestPairingL2 L F k) =
        coordinateChangeTestPairingL2 L
          (coordinateChangeTranslatedTest F k d) k := by
    change S (k⁻¹ ^ 2 • ∫ t, coordinateChangeTestPairingIntegrand L F k t) =
      k⁻¹ ^ 2 • ∫ t, coordinateChangeTestPairingIntegrand L
        (coordinateChangeTranslatedTest F k d) k t
    rw [map_smul]
    have hcomm : S (∫ t, coordinateChangeTestPairingIntegrand L F k t) =
        ∫ t, S (coordinateChangeTestPairingIntegrand L F k t) := by
      exact (S.toContinuousLinearMap.integral_comp_comm hInt).symm
    rw [hcomm]
    have hfun : (fun t : DiagonalPoint =>
        S (coordinateChangeTestPairingIntegrand L F k t)) =
      fun t => F (coordinateChangeRescale k t) •
        (coordinateChangeG_L2 L (t + d) - coordinateChangeG_L2 L d) := by
      funext t
      simp only [coordinateChangeTestPairingIntegrand, map_smul, hGshift]
    rw [integral_congr_ae (ae_of_all _ fun t => congrFun hfun t)]
    rw [show (fun t : DiagonalPoint =>
        F (coordinateChangeRescale k t) •
          (coordinateChangeG_L2 L (t + d) - coordinateChangeG_L2 L d)) =
      (fun t => F (coordinateChangeRescale k t) • coordinateChangeG_L2 L (t + d)) -
        (fun t => F (coordinateChangeRescale k t) • coordinateChangeG_L2 L d) by
          funext t; exact smul_sub _ _ _]
    have hconstInt :
        (∫ t, F (coordinateChangeRescale k t) • coordinateChangeG_L2 L d) =
          (∫ t, F (coordinateChangeRescale k t)) • coordinateChangeG_L2 L d :=
      integral_smul_const _ _
    calc
      k⁻¹ ^ 2 • ∫ t, (fun t => F (coordinateChangeRescale k t) •
          coordinateChangeG_L2 L (t + d)) t -
          (fun t => F (coordinateChangeRescale k t) • coordinateChangeG_L2 L d) t =
          k⁻¹ ^ 2 • ((∫ t, F (coordinateChangeRescale k t) •
            coordinateChangeG_L2 L (t + d)) -
            ∫ t, F (coordinateChangeRescale k t) • coordinateChangeG_L2 L d) := by
        rw [integral_sub hI1 hI2]
      _ = k⁻¹ ^ 2 • ∫ t, F (coordinateChangeRescale k t) •
            coordinateChangeG_L2 L (t + d) := by
        rw [hconstInt, hzero']
        simp
      _ = k⁻¹ ^ 2 • ∫ t, coordinateChangeTestPairingIntegrand L
            (coordinateChangeTranslatedTest F k d) k t := by rw [hchange]
  simpa [d] using hidentity

/- Internal quantitative bound; the source statement with the limiting clause follows below. -/
private theorem coordinateChange_microscopic_height_shift_bound
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (F : DiagonalPoint → ℝ) (z : HexCoord) {D : ℝ≥0} (hF : LipschitzWith D F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ k : ℝ,
      1 + ‖diagonalPointOfHexCoord z‖ ≤ k →
      ‖Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z)
          (coordinateChangeTestPairingL2 L F k) -
        coordinateChangeTestPairingL2 L F k‖ ≤
        C_F * ‖diagonalPointOfHexCoord z‖ * Real.sqrt (Real.log (2 + k)) / k := by
  have hD (x y : DiagonalPoint) :
      |F x - F y| ≤ (D : ℝ) * ‖x - y‖ := by
    have h := hF.dist_le_mul x y
    simpa [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using h
  obtain ⟨R, hR₁, hR⟩ := coordinateChangeTest_support_radius F hcompact
  obtain ⟨C, C', hC, hC', hmoment, _, _, _⟩ :=
    lem_diagonal_height_second_moment L hvar
  let d : DiagonalPoint := diagonalPointOfHexCoord z
  let A : ℝ := 1 + Real.log (2 * (R + 2)) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by
    dsimp [A]
    have harg : 1 ≤ 2 * (R + 2) := by linarith
    exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg harg) hlog2.le)
  have hCmulA : 0 ≤ C * A := mul_nonneg hC hA
  let C_F : ℝ := 4 * (D : ℝ) * (R + 1) ^ 2 * Real.sqrt (C * A)
  refine ⟨C_F, ?_, ?_⟩
  · positivity
  · intro k hksize
    change 1 + ‖d‖ ≤ k at hksize
    have hk : 0 < k := by
      have hnorm : 0 ≤ ‖d‖ := norm_nonneg d
      have h1 : 1 ≤ 1 + ‖d‖ := by linarith
      exact lt_of_lt_of_le (by norm_num) (h1.trans hksize)
    have hdk : ‖d‖ ≤ k := by
      have hnorm : 0 ≤ ‖d‖ := norm_nonneg d
      linarith
    let q : DiagonalPoint → ℝ := coordinateChangeTranslatedTest F k d - F
    have hscale : ∀ t : DiagonalPoint,
        ‖coordinateChangeRescale k t‖ = ‖t‖ / k :=
      fun t => coordinateChangeRescale_norm k hk t
    have hdelta : ‖coordinateChangeRescale k d‖ ≤ 1 := by
      rw [hscale]
      exact (div_le_one hk).2 hdk
    have htranslated : LipschitzWith D (coordinateChangeTranslatedTest F k d) :=
      coordinateChangeTranslatedTest_lipschitz F k d hF
    have htranslatedCompact : HasCompactSupport (coordinateChangeTranslatedTest F k d) :=
      coordinateChangeTranslatedTest_hasCompactSupport F k d hcompact
    have hq : LipschitzWith (2 * D) q := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h₁ := htranslated.dist_le_mul x y
      have h₂ := hF.dist_le_mul x y
      change |(coordinateChangeTranslatedTest F k d x - F x) -
        (coordinateChangeTranslatedTest F k d y - F y)| ≤ _
      have htriangle := abs_sub_le
        (coordinateChangeTranslatedTest F k d x -
          coordinateChangeTranslatedTest F k d y) 0 (F x - F y)
      rw [Real.dist_eq] at h₁ h₂
      have htriangle' :
          |(coordinateChangeTranslatedTest F k d x - F x) -
            (coordinateChangeTranslatedTest F k d y - F y)| ≤
          |coordinateChangeTranslatedTest F k d x -
            coordinateChangeTranslatedTest F k d y| + |F x - F y| := by
        calc
          _ = |(coordinateChangeTranslatedTest F k d x -
              coordinateChangeTranslatedTest F k d y) - (F x - F y)| := by
                congr 1 <;> ring
          _ ≤ |coordinateChangeTranslatedTest F k d x -
                coordinateChangeTranslatedTest F k d y - 0| +
              |0 - (F x - F y)| := by
                exact htriangle
          _ = |coordinateChangeTranslatedTest F k d x -
                coordinateChangeTranslatedTest F k d y| + |F x - F y| := by
                simp [abs_sub_comm]
      calc
        _ ≤ |coordinateChangeTranslatedTest F k d x -
            coordinateChangeTranslatedTest F k d y| + |F x - F y| := htriangle'
        _ ≤ (D : ℝ) * dist x y + (D : ℝ) * dist x y := add_le_add h₁ h₂
        _ = (2 * (D : ℝ)) * dist x y := by ring
    have hqCompact : HasCompactSupport q := by
      dsimp [q]
      exact htranslatedCompact.sub hcompact
    have hpair := coordinateChangeTestPairingL2_liftShift
      L F k z hk hF hcompact hzero
    have htransInt := coordinateChangeTestPairingIntegrand_integrable
      L (coordinateChangeTranslatedTest F k d) k hk.ne' htranslated htranslatedCompact
    have hbaseInt := coordinateChangeTestPairingIntegrand_integrable
      L F k hk.ne' hF hcompact
    have hqInt := coordinateChangeTestPairingIntegrand_integrable
      L q k hk.ne' hq hqCompact
    have hdiff : coordinateChangeTestPairingL2 L
        (coordinateChangeTranslatedTest F k d) k - coordinateChangeTestPairingL2 L F k =
        k⁻¹ ^ 2 • ∫ t, coordinateChangeTestPairingIntegrand L q k t := by
      unfold coordinateChangeTestPairingL2
      rw [← smul_sub, ← integral_sub htransInt hbaseInt]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      simp [q, coordinateChangeTestPairingIntegrand, sub_smul]
    let B : ℝ := k * (R + 1)
    have hbox : ∀ t ∉ coordinateChangeBox B,
        coordinateChangeTestPairingIntegrand L q k t = 0 := by
      intro t ht
      have htlarge : B < ‖t‖ := by
        have : ¬ ‖t‖ ≤ B := by simpa [coordinateChangeBox] using ht
        exact lt_of_not_ge this
      have hxlarge : R + 1 < ‖coordinateChangeRescale k t‖ := by
        rw [hscale t, lt_div_iff₀ hk]
        dsimp [B] at htlarge
        nlinarith [htlarge]
      have hylarge :
          R < ‖coordinateChangeRescale k t - coordinateChangeRescale k d‖ := by
        have htri : ‖coordinateChangeRescale k t‖ ≤
            ‖coordinateChangeRescale k t - coordinateChangeRescale k d‖ +
              ‖coordinateChangeRescale k d‖ := by
          have heq : coordinateChangeRescale k t =
              (coordinateChangeRescale k t - coordinateChangeRescale k d) +
                coordinateChangeRescale k d := by abel
          calc
            ‖coordinateChangeRescale k t‖ =
                ‖(coordinateChangeRescale k t - coordinateChangeRescale k d) +
                  coordinateChangeRescale k d‖ := congrArg norm heq
            _ ≤ ‖coordinateChangeRescale k t - coordinateChangeRescale k d‖ +
                ‖coordinateChangeRescale k d‖ := norm_add_le _ _
        linarith
      have hzero1 : F (coordinateChangeRescale k t) = 0 := by
        by_contra hn
        have := hR _ hn
        linarith
      have hzero2 : F (coordinateChangeRescale k t - coordinateChangeRescale k d) = 0 := by
        by_contra hn
        have := hR _ hn
        linarith
      simp [q, coordinateChangeTestPairingIntegrand, coordinateChangeTranslatedTest,
        hzero1, hzero2]
    have hboxNorm : ∀ t ∈ coordinateChangeBox B,
        ‖coordinateChangeTestPairingIntegrand L q k t‖ ≤
          (D : ℝ) * (‖d‖ / k) * Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k)) := by
      intro t ht
      have htnorm : ‖t‖ ≤ B := by simpa [coordinateChangeBox] using ht
      have hlength : coordinateLength t ≤ 2 * B :=
        (coordinateLength_le_two_norm t).trans (by nlinarith [htnorm])
      have harg : 2 + coordinateLength t ≤ 2 * (R + 2) * (2 + k) := by
        dsimp [B] at hlength ⊢
        nlinarith [hlength, hR₁, hk]
      have hlogbound : Real.log (2 + coordinateLength t) ≤ A * Real.log (2 + k) := by
        have hlen0 : 0 ≤ coordinateLength t := by
          unfold coordinateLength
          positivity
        have hlogsmall : Real.log (2 + coordinateLength t) ≤
            Real.log (2 * (R + 2) * (2 + k)) :=
          Real.log_le_log (by linarith) harg
        have hlogprod : Real.log (2 * (R + 2) * (2 + k)) =
            Real.log (2 * (R + 2)) + Real.log (2 + k) := by
          rw [Real.log_mul (by positivity) (by positivity)]
        have hlogk : Real.log 2 ≤ Real.log (2 + k) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hratio : 1 ≤ Real.log (2 + k) / Real.log 2 := by
          have hh := div_le_div_of_nonneg_right hlogk hlog2.le
          simpa [hlog2.ne'] using hh
        have hc : 0 ≤ Real.log (2 * (R + 2)) :=
          Real.log_nonneg (by nlinarith [hR₁])
        have hc' : Real.log (2 * (R + 2)) ≤
            Real.log (2 * (R + 2)) * (Real.log (2 + k) / Real.log 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hratio hc]
        calc
          Real.log (2 + coordinateLength t) ≤
              Real.log (2 * (R + 2)) + Real.log (2 + k) :=
                hlogsmall.trans_eq hlogprod
          _ ≤ A * Real.log (2 + k) := by
                dsimp [A]
                have hsum := add_le_add_right hc' (Real.log (2 + k))
                calc
                  Real.log (2 * (R + 2)) + Real.log (2 + k) ≤
                      Real.log (2 * (R + 2)) *
                        (Real.log (2 + k) / Real.log 2) + Real.log (2 + k) := by
                    simpa [add_comm, add_left_comm] using hsum
                  _ = (1 + Real.log (2 * (R + 2)) / Real.log 2) *
                      Real.log (2 + k) := by ring
      have hmoment' : coordinateChangeGSecondMoment L t ≤ C * A * Real.log (2 + k) := by
        have hlen0 : 0 ≤ coordinateLength t := by
          unfold coordinateLength
          positivity
        have hlognonneg : 0 ≤ Real.log (2 + coordinateLength t) :=
          Real.log_nonneg (by linarith [hlen0])
        have hbase := hmoment t
        have hmul := mul_le_mul_of_nonneg_left hlogbound hC
        nlinarith
      have hlogkNonneg : 0 ≤ Real.log (2 + k) :=
        Real.log_nonneg (by linarith)
      have hG : ‖coordinateChangeG_L2 L t‖ ≤
          Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k)) := by
        rw [coordinateChangeG_L2_norm_eq_sqrt_secondMoment]
        rw [← Real.sqrt_mul hCmulA]
        exact Real.sqrt_le_sqrt hmoment'
      have hdiffval : |q (coordinateChangeRescale k t)| ≤ (D : ℝ) * (‖d‖ / k) := by
        dsimp [q, coordinateChangeTranslatedTest]
        have hD' := hD (coordinateChangeRescale k t - coordinateChangeRescale k d)
          (coordinateChangeRescale k t)
        simpa [hscale d] using hD'
      rw [coordinateChangeTestPairingIntegrand, norm_smul, Real.norm_eq_abs]
      calc
        |q (coordinateChangeRescale k t)| * ‖coordinateChangeG_L2 L t‖ ≤
            ((D : ℝ) * (‖d‖ / k)) *
              (Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k))) :=
                mul_le_mul hdiffval hG (norm_nonneg _) (by positivity)
        _ = (D : ℝ) * (‖d‖ / k) * Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k)) := by ring
    have hset : ‖∫ t in coordinateChangeBox B,
        coordinateChangeTestPairingIntegrand L q k t‖ ≤
        ((D : ℝ) * (‖d‖ / k) * Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k))) *
          volume.real (coordinateChangeBox B) :=
      norm_setIntegral_le_of_norm_le_const
        (coordinateChangeBox_measure_lt_top B) hboxNorm
    have hintbox :
        ∫ t in coordinateChangeBox B, coordinateChangeTestPairingIntegrand L q k t ∂volume =
          ∫ t, coordinateChangeTestPairingIntegrand L q k t ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (f := coordinateChangeTestPairingIntegrand L q k)
        (s := coordinateChangeBox B) hbox
    have hnormIntegral : ‖∫ t, coordinateChangeTestPairingIntegrand L q k t‖ ≤
        ((D : ℝ) * (‖d‖ / k) * Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k))) *
          volume.real (coordinateChangeBox B) := by
      rw [← hintbox]
      exact hset
    rw [hpair, hdiff, norm_smul]
    have hscalar : ‖k⁻¹ ^ 2‖ = k⁻¹ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hscalar]
    have hvol := coordinateChangeBox_measure_real B (by dsimp [B]; positivity)
    rw [hvol] at hnormIntegral
    calc
      k⁻¹ ^ 2 * ‖∫ t, coordinateChangeTestPairingIntegrand L q k t‖ ≤
          k⁻¹ ^ 2 *
            (((D : ℝ) * (‖d‖ / k) * Real.sqrt (C * A) * Real.sqrt (Real.log (2 + k))) *
              (4 * B ^ 2)) := by
                exact mul_le_mul_of_nonneg_left hnormIntegral (sq_nonneg (k⁻¹))
        _ = (4 * (D : ℝ) * (R + 1) ^ 2 * Real.sqrt (C * A)) *
            ‖d‖ * Real.sqrt (Real.log (2 + k)) / k := by
              dsimp [B]
              field_simp
              <;> ring

/-- The microscopic translation estimate for a compactly supported Lipschitz test. The proof
uses only its Lipschitz constant in the translation difference. The quantitative estimate is part of
the Lean argument: the proof of Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`])
states no rate and argues qualitatively, by tightness and continuity of translations in local H⁻ˢ. -/
theorem coordinateChange_microscopic_height_shift_lipschitz
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (F : DiagonalPoint → ℝ) (z : HexCoord) {D : ℝ≥0} (hF : LipschitzWith D F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      (∀ k : ℝ, 1 + ‖diagonalPointOfHexCoord z‖ ≤ k →
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖ ≤
          C_F * ‖diagonalPointOfHexCoord z‖ * Real.sqrt (Real.log (2 + k)) / k) ∧
      Tendsto (fun k : ℝ =>
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖) atTop (𝓝 0) := by
  obtain ⟨C_F, hC_F, hbound⟩ :=
    coordinateChange_microscopic_height_shift_bound L hvar F z hF hcompact hzero
  refine ⟨C_F, hC_F, hbound, ?_⟩
  have hrate := coordinateChange_sqrtLog_div_tendsto_zero
  have hlim' : Tendsto
      (fun k : ℝ => C_F * ‖diagonalPointOfHexCoord z‖ *
        (Real.sqrt (Real.log (2 + k)) / k)) atTop
      (𝓝 (C_F * ‖diagonalPointOfHexCoord z‖ * 0)) :=
    hrate.const_mul (C_F * ‖diagonalPointOfHexCoord z‖)
  have hlim : Tendsto
      (fun k : ℝ => C_F * ‖diagonalPointOfHexCoord z‖ *
        (Real.sqrt (Real.log (2 + k)) / k)) atTop (𝓝 0) := by
    simpa using hlim'
  have hbound' : ∀ᶠ k : ℝ in atTop,
      ‖Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z)
          (coordinateChangeTestPairingL2 L F k) -
        coordinateChangeTestPairingL2 L F k‖ ≤
        C_F * ‖diagonalPointOfHexCoord z‖ *
          (Real.sqrt (Real.log (2 + k)) / k) := by
    filter_upwards [eventually_ge_atTop (1 + ‖diagonalPointOfHexCoord z‖)] with k hk
    have h := hbound k hk
    convert h using 1 <;> ring
  exact squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) hbound' hlim

/-!
**Helper statement — a quantitative Lipschitz estimate of the Lean argument for a step of the proof of
Proposition 6.6 [`prop:physical-height-transfer`]** (§6.1 [`sec:quantitative-coordinate-change`]; the paper argues this step qualitatively)

```lean
theorem coordinateChange_microscopic_height_shift_lipschitz
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (F : DiagonalPoint → ℝ) (z : HexCoord) {D : ℝ≥0} (hF : LipschitzWith D F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      (∀ k : ℝ, 1 + ‖diagonalPointOfHexCoord z‖ ≤ k →
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖ ≤
          C_F * ‖diagonalPointOfHexCoord z‖ * Real.sqrt (Real.log (2 + k)) / k) ∧
      Tendsto (fun k : ℝ =>
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖) atTop (𝓝 0)
```

The finite-scale translation difference uses only `D`, with its bound of order
`sqrt(log k) / k`; no smooth approximation or scale-uniform approximation estimate is involved.
The smooth form below is retained as a corollary.
-/

/-!
**Statement — the proof of Proposition 6.6 [`prop:physical-height-transfer`]** (§6.1 [`sec:quantitative-coordinate-change`])

```lean
theorem coordinateChange_microscopic_height_shift
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (F : DiagonalPoint → ℝ) (z : HexCoord) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      (∀ k : ℝ, 1 + ‖diagonalPointOfHexCoord z‖ ≤ k →
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖ ≤
          C_F * ‖diagonalPointOfHexCoord z‖ * Real.sqrt (Real.log (2 + k)) / k) ∧
      Tendsto (fun k : ℝ =>
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖) atTop (𝓝 0)
```

- Variance input: `hvar` is the single conditional helper premise,
  `HmsosDiagonalHeightSecondMoment L`, an expanded Lean form of the moment hypothesis of Proposition 6.6 [`prop:physical-height-transfer`] (see its docstring).
- Test setup: `F`, `hF`, `hcompact`, and `hzero` give a smooth compactly supported, integral-zero
  diagonal test function, matching the setup before the proof of Proposition 6.6 [`prop:physical-height-transfer`].
- Fixed translation: `z : HexCoord` is a fixed diagonal lattice shift, as in the conditioning step of
  the proof of Proposition 6.6 [`prop:physical-height-transfer`].
- Large-scale quantifier: `∀ k`, with `1 + ‖diagonalPointOfHexCoord z‖ ≤ k`, is a threshold of the
  Lean argument; the paper states no threshold.
- Norm conclusion: the first conjunct is a quantitative L² estimate of the Lean proof, with rate
  `C_F |z| sqrt(log(2+k))/k`; the paper states no rate.
- Limit conclusion: the final `Tendsto` says that this L² difference vanishes as `k → ∞`. The paper
  argues qualitatively: a lattice shift changes the field by a quantity tending to zero in
  probability, by tightness and continuity of translations in local H⁻ˢ.

The constant is uniform in the displacement and scale for the fixed test and fixed stationary law.
-/
theorem coordinateChange_microscopic_height_shift
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (F : DiagonalPoint → ℝ) (z : HexCoord) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      (∀ k : ℝ, 1 + ‖diagonalPointOfHexCoord z‖ ≤ k →
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖ ≤
          C_F * ‖diagonalPointOfHexCoord z‖ * Real.sqrt (Real.log (2 + k)) / k) ∧
      Tendsto (fun k : ℝ =>
        ‖Lp.compMeasurePreserving (liftShift z)
            (coordinateChangeLiftShift_measurePreserving L z)
            (coordinateChangeTestPairingL2 L F k) -
          coordinateChangeTestPairingL2 L F k‖) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    hcompact hF (by norm_num)
  exact coordinateChange_microscopic_height_shift_lipschitz
    L hvar F z hD hcompact hzero

/-! ### HELPER Statement — the `L²`-valued continuum test pairing

`coordinateChangeTestPairingL2` is the Bochner integral of `F(t/k) g(t)` in `Lp ℝ 2 L.measure`,
with the source factor `k⁻²`. It is the `L²` representation of `X_k(F)` from
§6.1 [`sec:quantitative-coordinate-change`]. `coordinateChangeTestPairingIntegrand_integrable` proves
well-definedness for smooth compactly supported tests and nonzero scale. No additional premise is
used.
-/

end TiltedIsing.Impl.Transfer

end
