-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVCellCutoff
public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import all TiltedIsing.Impl.RG.GaussianUVModeConservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all TiltedIsing.Impl.RG.GaussianUVCellCutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Global mass convergence of the centered ultraviolet cell -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

private theorem tail_enorm_le {D : AdaptedInfraredCutoffData} {c R : ℝ} (hc : 0 ≤ c)
    (hR : 0 ≤ R) (Y : Momentum → ℂ) :
    (∫⁻ z in {z : Momentum | planeNorm z ≤ R}ᶜ, ‖Y z‖ₑ) ≤
      (ENNReal.ofReal ((1 + packet8UVLengthUnit D * R)^2))⁻¹ *
        ∫⁻ z, ‖Y z‖ₑ * packet8UVPairWeight D c z := by
  let A := ENNReal.ofReal ((1 + packet8UVLengthUnit D * R)^2)
  let E := {z : Momentum | planeNorm z ≤ R}ᶜ
  have hs := lengthUnit_pos D
  have hA : A ≠ 0 := ne_of_gt (show 0 < A from ENNReal.ofReal_pos.mpr (by positivity))
  have hA' : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hE : MeasurableSet E := (measurableSet_le (by fun_prop [planeNorm]) measurable_const).compl
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hA) (Or.inl hA'),
    mul_comm, ← lintegral_const_mul' _ _ hA']
  calc
    _ ≤ ∫⁻ z in E, ‖Y z‖ₑ * packet8UVPairWeight D c z := setLIntegral_mono' hE fun z hz => ?_
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hzR : R ≤ planeNorm z := le_of_lt (lt_of_not_ge hz)
  rw [mul_comm A]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold A packet8UVPairWeight
  apply ENNReal.ofReal_le_ofReal
  have hNum : 1 + packet8UVLengthUnit D * R ≤ 1 + packet8UVLengthUnit D * planeNorm z := by
    gcongr
  have hExp : 1 ≤ Real.exp (c * Real.sqrt (packet8UVLengthUnit D * planeNorm z)) :=
    Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _))
  exact (pow_le_pow_left₀ (by positivity) hNum 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) hExp)

/-- The selected torus coefficient, extended by zero from its centered
cell, converges in global L¹ to the selected measured plane coefficient. -/
theorem packet8UV_YL_indicator_tendsto_L1 {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) (a b : Bool) (j : ℕ) :
    let C (L : ℝ) := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
    let Y L := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b) j
    Tendsto (fun L => ∫⁻ z, ‖(C L).indicator (Y L) z - coeff d a b j z‖ₑ) atTop (𝓝 0) := by
  classical
  intro C Y
  let U L := (C L).indicator (Y L)
  let V := coeff d a b j
  let w := packet8UVPairWeight D d.c'
  have hc := d.limits.1.le
  have hs := lengthUnit_pos D
  have hC (L : ℝ) : MeasurableSet (C L) := measurableSet_Ico.prod measurableSet_Ico
  have hY (L : ℝ) : AEStronglyMeasurable (Y L) volume :=
    d.limits.2.2.choose_spec.choose_spec.1 L _ _ j
  have hU (L : ℝ) : AEStronglyMeasurable (U L) volume := (hY L).indicator (hC L)
  let M := ENNReal.ofReal (d.C / d.γ ^ j)
  let M' := ENNReal.ofReal (1 / d.γ ^ j) + ENNReal.ofReal (1 / d.γ ^ j) + M
  have hUmass : ∀ᶠ L : ℝ in atTop, (∫⁻ z, ‖U L z‖ₑ * w z) ≤ M := by
    filter_upwards [(cofinal D).1] with L hL
    have hEq (z : Momentum) : ‖U L z‖ₑ * w z =
        (C L).indicator (fun y => ‖Y L y‖ₑ * w y) z := by
      by_cases hz : z ∈ C L <;> simp [U, hz]
    simp_rw [hEq]
    rw [lintegral_indicator (hC L)]
    exact packet8UVYL_cell_orderMass_le d hL a b j
  have hVmass : (∫⁻ z, ‖V z‖ₑ * w z) ≤ M' := packet8UVYinf_order_global_weight_bound d a b j
  let K (R : ℝ) := {z : Momentum | planeNorm z ≤ R}
  let Q (R : ℝ) := (ENNReal.ofReal ((1 + packet8UVLengthUnit D * R)^2))⁻¹
  have hK (R : ℝ) : MeasurableSet (K R) := by
    change MeasurableSet {z : Momentum | planeNorm z ≤ R}
    exact measurableSet_le (by fun_prop [planeNorm]) measurable_const
  have hTail : Tendsto Q atTop (𝓝 0) := by
    have ha : Tendsto (fun R : ℝ => 1 + packet8UVLengthUnit D * R) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hs)
    have hb : Tendsto (fun R : ℝ => ENNReal.ofReal ((1 + packet8UVLengthUnit D * R)⁻¹ ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((0 : ℝ)^2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_inv_atTop_zero.comp ha).pow 2)
    have hEq : ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal ((1 + packet8UVLengthUnit D * R)⁻¹ ^ 2) = Q R := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hpos : 0 < 1 + packet8UVLengthUnit D * R := by positivity
      rw [inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hpos 2)]
    exact (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
      hb.congr' hEq)
  have hSmallTail : Tendsto (fun R => Q R * M + Q R * M') atTop (𝓝 0) := by
    have hM : M ≠ ∞ := ENNReal.ofReal_ne_top
    have hM' : M' ≠ ∞ := by dsimp [M', M]; finiteness
    simpa only [zero_mul, zero_add] using (ENNReal.Tendsto.mul_const hTail (Or.inr hM)).add
      (ENNReal.Tendsto.mul_const hTail (Or.inr hM'))
  apply tendsto_order.mpr
  refine ⟨fun ε hε => (not_lt_zero hε).elim, ?_⟩
  intro ε hε
  obtain ⟨e, he₀, heε⟩ := exists_between hε
  let δ := e / 2
  have hδ : 0 < δ := ENNReal.div_pos he₀.ne' (by norm_num)
  have hδε : δ + δ < ε := (e.add_halves).trans_lt heε
  have hTsmall := hSmallTail.eventually (gt_mem_nhds hδ)
  obtain ⟨R, hR, hRsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and hTsmall).exists
  have hCell : ∀ᶠ L : ℝ in atTop, K R ⊆ C L := by
    filter_upwards [eventually_ge_atTop (2 * R + 1)] with L hL z hz
    have hx := abs_le.mp ((abs_fst_le_planeNorm z).trans hz)
    have hy := abs_le.mp ((abs_snd_le_planeNorm z).trans hz)
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hLoc := d.limits.2.2.choose_spec.choose_spec.2.2.2
    (packet8ChiralitySign a) (packet8ChiralitySign b) j R hR
  filter_upwards [hUmass, hCell, hLoc.eventually (gt_mem_nhds hδ)] with L hML hCL hL
  rw [← lintegral_add_compl _ (hK R)]
  have hIn : (∫⁻ z in K R, ‖U L z - V z‖ₑ) < δ := by
    apply lt_of_le_of_lt _ hL
    apply setLIntegral_mono' (hK R) (fun z hz => ?_)
    rw [show U L z = Y L z from indicator_of_mem (hCL hz) _]
    exact le_mul_of_one_le_right bot_le (weight_one_le D hc z)
  have hOut : (∫⁻ z in (K R)ᶜ, ‖U L z - V z‖ₑ) ≤ Q R * M + Q R * M' := by
    apply (lintegral_mono (fun z => enorm_sub_le (a := U L z) (b := V z))).trans
    rw [lintegral_add_left' ((hU L).enorm.mono_measure Measure.restrict_le_self)]
    exact add_le_add ((tail_enorm_le hc hR.le (U L)).trans
      (mul_le_mul_of_nonneg_left hML zero_le)) ((tail_enorm_le hc hR.le V).trans
      (mul_le_mul_of_nonneg_left hVmass zero_le))
  exact (add_le_add hIn.le (hOut.trans hRsmall.le)).trans_lt hδε

/-- Testing the measured torus coefficients against the real-period
Fourier mesh converges to testing their plane coefficient. -/
theorem packet8UV_cell_test_period_tendsto {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) (a b : Bool) (j : ℕ) (φ : Momentum → ℂ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    let C (L : ℝ) := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
    let Y L := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b) j
    Tendsto (fun L => ∫ z in C L, Y L z * packet7C3WardUVPeriodicTest 1 L φ (-z)) atTop
      (𝓝 (∫ z, coeff d a b j z * packet7C3WardUVPlaneTest 1 φ (-z))) := by
  classical
  intro C Y
  let V := coeff d a b j
  let U L := (C L).indicator (Y L)
  let S (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 L, le_max_left _ _⟩
  have hS : Tendsto S atTop atTop :=
    tendsto_atTop.2 fun x => (eventually_ge_atTop x.val).mono fun L hL =>
      hL.trans (le_max_right _ _)
  let T L (z : Momentum) := packet7C3WardUVPeriodicTest 1 (S L).val φ (-z)
  let F (z : Momentum) := packet7C3WardUVPlaneTest 1 φ (-z)
  obtain ⟨hT, hpt, B, hB, hb⟩ := packet7C3WardUVPeriodicTest_tendsto 1 φ hφ hcφ
  have hb' : ∀ᶠ L : ℝ in atTop, ∀ z, ‖T L z‖ ≤ B :=
    (hS.eventually hb).mono fun L h z => h (-z)
  have hTc (L : ℝ) : Continuous (T L) := (hT (S L)).comp continuous_neg
  have hiV : Integrable V := integrableUV d a b j
  have hv : Tendsto (fun L => ∫ z, V z * T L z) atTop
      (𝓝 (∫ z, V z * F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => B * ‖V z‖)
      (.of_forall fun L => hiV.aestronglyMeasurable.mul (hTc L).aestronglyMeasurable)
      (hb'.mono fun L h => .of_forall fun z => ?_) (hiV.norm.const_mul B) (.of_forall fun z => ?_)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)
    · exact ((hpt (-z)).comp hS).const_mul (V z)
  have hC (L : ℝ) : MeasurableSet (C L) := measurableSet_Ico.prod measurableSet_Ico
  have hdiff : Tendsto (fun L => (∫ z, U L z * T L z) - (∫ z, V z * T L z))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    have hm := packet8UV_YL_indicator_tendsto_L1 d a b j
    have hmajor : Tendsto (fun L : ℝ => ENNReal.ofReal B * ∫⁻ z, ‖U L z - V z‖ₑ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hm (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [(cofinal D).1, hb'] with L hL h
    have hy := d.limits.2.2.choose_spec.choose_spec.1 L
      (packet8ChiralitySign a) (packet8ChiralitySign b) j
    have hiY : IntegrableOn (Y L) (C L) := cell_integrable_of_weightedMass d.limits.1.le hy
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packet8UVYL_cell_orderMass_le d hL a b j))
    have hiU : Integrable (U L) := hiY.integrable_indicator (hC L)
    rw [← integral_sub (hiU.mul_bdd (hTc L).aestronglyMeasurable (.of_forall h))
      (hiV.mul_bdd (hTc L).aestronglyMeasurable (.of_forall h))]
    simp only [← sub_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [enorm_mul, mul_comm, ← ofReal_norm (T L z)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h z)) zero_le
  have hp := (hdiff.add hv).congr (fun L => sub_add_cancel _ _)
  rw [zero_add] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hEq (z : Momentum) : U L z * T L z =
      (C L).indicator (fun y => Y L y * packet7C3WardUVPeriodicTest 1 L φ (-y)) z := by
    by_cases hz : z ∈ C L <;> simp [U, T, S, max_eq_right hL, hz]
  simp_rw [hEq]
  exact integral_indicator (hC L)

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
