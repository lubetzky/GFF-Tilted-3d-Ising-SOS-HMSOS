-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMeasuredMass
import Mathlib.Tactic

/-! # Weighted mass and cutoff passage on the ultraviolet cell -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

private theorem lengthUnit_pos (D : AdaptedInfraredCutoffData) :
    0 < packet8UVLengthUnit D :=
  div_pos D.shell.dStar.property (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))

private theorem weight_one_le (D : AdaptedInfraredCutoffData) {c : ℝ} (hc : 0 ≤ c)
    (z : Momentum) : 1 ≤ packet8UVPairWeight D c z := by
  rw [packet8UVPairWeight, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_nonneg (lengthUnit_pos D).le (planeNorm_nonneg z)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))

/-- Each finite coefficient inherits the geometric order bound at the
weaker weight of the selected measured limit. -/
theorem packet8UVYkernel_cell_orderMass_le {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {L : ℝ} (hL : 8 ≤ packet8UVTorusSize D L) {N : ℤ}
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N) (a b : Bool) (j : ℕ) :
    packet8UVPairNorm D d.c' L
      (packet8UVYkernel D j L N (packet8ChiralitySign a) (packet8ChiralitySign b)) ≤
        ENNReal.ofReal (d.C / d.γ ^ j) := by
  let U r := packet8UVYkernel D r L N (packet8ChiralitySign a) (packet8ChiralitySign b)
  have hγ := (abs_nonneg g).trans_lt (d.small.trans_le (min_le_left _ _))
  have hTerm : ENNReal.ofReal d.γ ^ j * packet8UVPairNorm D d.c L (U j) ≤
      ENNReal.ofReal d.C :=
    (ENNReal.le_tsum (f := fun r => ENNReal.ofReal d.γ ^ r * packet8UVPairNorm D d.c L (U r)) j).trans
      (d.majorant L hL N hN _ _)
  apply le_trans (b := packet8UVPairNorm D d.c L (U j))
  · apply lintegral_mono
    intro z
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    unfold packet8UVPairWeight
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right d.limits.2.1.le (Real.sqrt_nonneg _)))
      (sq_nonneg _))
  · have hγj : 0 < d.γ ^ j := pow_pos hγ j
    rw [ENNReal.ofReal_div_of_pos hγj, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hγj).ne') (Or.inl ENNReal.ofReal_ne_top)]
    simpa only [ENNReal.ofReal_pow hγ.le, mul_comm] using hTerm

/-- A coefficient of the fixed-period measured limit has the same weighted
mass bound as the finite coefficient. -/
theorem packet8UVYL_cell_orderMass_le {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {L : ℝ} (hL : 8 ≤ packet8UVTorusSize D L) (a b : Bool) (j : ℕ) :
    let Y := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b) j
    packet8UVPairNorm D d.c' L Y ≤ ENNReal.ofReal (d.C / d.γ ^ j) := by
  intro Y
  let U N := packet8UVYkernel D j L N (packet8ChiralitySign a) (packet8ChiralitySign b)
  let f N := packet8UVPairNorm D d.c' L (fun z => U N z - Y z)
  have hf : Tendsto f atTop (𝓝 0) :=
    d.limits.2.2.choose_spec.choose_spec.2.2.1 L hL _ _ j
  have hM : ∀ᶠ N : ℤ in atTop, packet8UVPairNorm D d.c' L Y ≤ f N +
      ENNReal.ofReal (d.C / d.γ ^ j) := by
    filter_upwards [(cofinal D).2] with N hN
    refine le_trans ?_ (add_le_add_right (packet8UVYkernel_cell_orderMass_le d hL hN a b j) _)
    let w := packet8UVPairWeight D d.c'
    have hw : Measurable w := by unfold w packet8UVPairWeight; fun_prop [GMT20Parameters.planeNorm]
    have hY := d.limits.2.2.choose_spec.choose_spec.1 L
      (packet8ChiralitySign a) (packet8ChiralitySign b) j
    have hU : Continuous (U N) := by unfold U packet8UVYkernel; fun_prop
    let μ := volume.restrict
      (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2))
    have hmeas : AEMeasurable (fun z => ‖U N z - Y z‖ₑ * w z) μ :=
      (((hU.aestronglyMeasurable.sub hY).enorm.mul hw.aemeasurable).mono_measure
        Measure.restrict_le_self)
    change (∫⁻ z, ‖Y z‖ₑ * w z ∂μ) ≤
      (∫⁻ z, ‖U N z - Y z‖ₑ * w z ∂μ) + (∫⁻ z, ‖U N z‖ₑ * w z ∂μ)
    rw [← lintegral_add_left' hmeas]
    refine lintegral_mono fun z => ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ zero_le
    have hi := enorm_add_le (Y z - U N z) (U N z)
    rw [sub_add_cancel, ← neg_sub (U N z) (Y z), enorm_neg] at hi
    exact hi
  have hSum : Tendsto (fun N => f N + ENNReal.ofReal (d.C / d.γ ^ j)) atTop
      (𝓝 (ENNReal.ofReal (d.C / d.γ ^ j))) := by
    simpa only [zero_add] using hf.add tendsto_const_nhds
  exact ge_of_tendsto hSum hM

private theorem integral_mul_norm_le_weightedMass
    (D : AdaptedInfraredCutoffData) {c B M : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (μ : Measure Momentum) (Y T : Momentum → ℂ)
    (hT : ∀ z, ‖T z‖ ≤ B)
    (hMass : (∫⁻ z, ‖Y z‖ₑ * packet8UVPairWeight D c z ∂μ) ≤ ENNReal.ofReal M) :
    ‖∫ z, Y z * T z ∂μ‖ ≤ B * M := by
  apply ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hM) |>.mp
  rw [ofReal_norm, ENNReal.ofReal_mul hB]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono (g := fun z => ENNReal.ofReal B *
    (‖Y z‖ₑ * packet8UVPairWeight D c z)) fun z => ?_).trans ?_
  · dsimp only
    rw [enorm_mul]
    calc
      _ ≤ ‖Y z‖ₑ * ENNReal.ofReal B :=
        mul_le_mul_of_nonneg_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hT z)) zero_le
      _ ≤ ENNReal.ofReal B * (‖Y z‖ₑ * packet8UVPairWeight D c z) := by
        rw [mul_comm (‖Y z‖ₑ), ← mul_assoc]
        exact le_mul_of_one_le_right bot_le (weight_one_le D hc z)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left hMass zero_le

private theorem cell_integrable_of_weightedMass {D : AdaptedInfraredCutoffData}
    {c L : ℝ} (hc : 0 ≤ c) {Y : Momentum → ℂ}
    (hY : AEStronglyMeasurable Y volume) (hM : packet8UVPairNorm D c L Y ≠ ∞) :
    IntegrableOn Y (Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)) := by
  refine ⟨hY.mono_measure Measure.restrict_le_self, ?_⟩
  exact hasFiniteIntegral_iff_enorm.mpr (lt_of_le_of_lt
    (lintegral_mono fun z => le_mul_of_one_le_right bot_le (weight_one_le D hc z))
    (lt_top_iff_ne_top.mpr hM))

/-- Testing a fixed-period cutoff limit against a bounded continuous
function preserves convergence, with the same signed integrals. -/
theorem packet8UV_cell_test_cutoff_tendsto {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {L : ℝ} (hL : 8 ≤ packet8UVTorusSize D L) (a b : Bool) (j : ℕ)
    (T : Momentum → ℂ) (hT : Continuous T) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, ‖T z‖ ≤ B) :
    let C := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
    let Y := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b) j
    Tendsto (fun N : ℤ => ∫ z in C, packet8UVYkernel D j L N
      (packet8ChiralitySign a) (packet8ChiralitySign b) z * T z) atTop
      (𝓝 (∫ z in C, Y z * T z)) := by
  intro C Y
  let U N := packet8UVYkernel D j L N (packet8ChiralitySign a) (packet8ChiralitySign b)
  have hY := d.limits.2.2.choose_spec.choose_spec.1 L
    (packet8ChiralitySign a) (packet8ChiralitySign b) j
  have hc := d.limits.1.le
  have hiY : IntegrableOn Y C := cell_integrable_of_weightedMass hc hY
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packet8UVYL_cell_orderMass_le d hL a b j))
  let μ := volume.restrict C
  have hT' : AEStronglyMeasurable T μ := hT.aestronglyMeasurable
  have hb' : ∀ᵐ z ∂μ, ‖T z‖ ≤ B := .of_forall hb
  have hiYT : Integrable (fun z => Y z * T z) μ := hiY.mul_bdd hT' hb'
  have hLim : Tendsto (fun N : ℤ => packet8UVPairNorm D d.c' L
      (fun z => U N z - Y z)) atTop (𝓝 0) :=
    d.limits.2.2.choose_spec.choose_spec.2.2.1 L hL _ _ j
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N : ℤ => ENNReal.ofReal B * packet8UVPairNorm D d.c' L
      (fun z => U N z - Y z)) atTop (𝓝 0) by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hLim (Or.inr ENNReal.ofReal_ne_top))
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [(cofinal D).2] with N hN
  have hU : Continuous (U N) := by unfold U packet8UVYkernel; fun_prop
  have hiU : IntegrableOn (U N) C := cell_integrable_of_weightedMass hc hU.aestronglyMeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packet8UVYkernel_cell_orderMass_le d hL hN a b j))
  change ‖(∫ z, U N z * T z ∂μ) - (∫ z, Y z * T z ∂μ)‖ₑ ≤ _
  rw [← integral_sub (hiU.mul_bdd hT' hb') hiYT]
  simp only [← sub_mul]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [packet8UVPairNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [enorm_mul]
  calc
    _ ≤ ‖U N z - Y z‖ₑ * ENNReal.ofReal B :=
      mul_le_mul_of_nonneg_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb z)) zero_le
    _ ≤ ENNReal.ofReal B * (‖U N z - Y z‖ₑ * packet8UVPairWeight D d.c' z) := by
      rw [mul_comm (‖U N z - Y z‖ₑ), ← mul_assoc]
      exact le_mul_of_one_le_right bot_le (weight_one_le D hc z)

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
