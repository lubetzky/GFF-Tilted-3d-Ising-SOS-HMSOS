-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVTestedCutoff
public import TiltedIsing.Impl.RG.GaussianUVCellVolume
public import TiltedIsing.Impl.RG.AtomicUVScalarChiralitySplit
import all TiltedIsing.Impl.RG.GaussianUVCellCutoff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The signed ultraviolet limit tested on the measured plane kernel -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

private theorem packet8UV_kernel_test_tsum {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) (a b : Bool) (T : Momentum → ℂ) (hT : Continuous T)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, ‖T z‖ ≤ B) :
    (∑' j : ℕ, (g : ℂ)^j * ∫ z, coeff d a b j z * T z) =
      ∫ z, kernel d a b z * T z := by
  let f (j : ℕ) (z : Momentum) := ((g : ℂ)^j * coeff d a b j z) * T z
  have hf (j : ℕ) : AEStronglyMeasurable (f j) volume :=
    ((d.limits.2.2.choose_spec.choose_spec.2.1
      (packet8ChiralitySign a) (packet8ChiralitySign b) j).const_mul _).mul
        hT.aestronglyMeasurable
  have hM : (∑' j : ℕ, ∫⁻ z, ‖f j z‖ₑ) ≠ ∞ := by
    let m (j : ℕ) (z : Momentum) := ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ *
      packet8UVPairWeight D d.c' z
    have hm (j : ℕ) : AEMeasurable (m j) volume := by
      have hY : AEStronglyMeasurable (coeff d a b j) volume :=
        d.limits.2.2.choose_spec.choose_spec.2.1 _ _ j
      have hw : Measurable (packet8UVPairWeight D d.c') := by
        fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
      exact (aemeasurable_const.mul hY.enorm).mul hw.aemeasurable
    have h : (∑' j, ∫⁻ z, m j z) ≠ ∞ := by
      rw [← lintegral_tsum hm]
      exact packet8UVYinf_weightedOrderMass_ne_top d a b
    have hTop : ENNReal.ofReal B * (∑' j, ∫⁻ z, m j z) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
    refine ne_top_of_le_ne_top hTop ?_
    calc
      _ ≤ ∑' j, ENNReal.ofReal B * ∫⁻ z, m j z := ?_
      _ = _ := ENNReal.tsum_mul_left
    apply ENNReal.tsum_le_tsum
    intro j
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only [f, m]
    rw [enorm_mul, enorm_mul, enorm_pow, ← ofReal_norm (g : ℂ), Complex.norm_real,
      Real.norm_eq_abs, ← ofReal_norm (T z)]
    calc
      _ ≤ (ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ) * ENNReal.ofReal B :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hb z)) zero_le
      _ ≤ _ := by
        rw [mul_comm _ (ENNReal.ofReal B)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right bot_le
          (weight_one_le D d.limits.1.le z)) zero_le
  simp only [kernel, ← tsum_mul_right]
  rw [integral_tsum hf hM]
  congr 1
  funext j
  simp only [f, mul_assoc, integral_const_mul]

/-- Keeping the complex Fourier product through both limits identifies
the labelled derivative-first scalar with the tested plane kernel on
every measured disc. -/
theorem packet8UV_labelled_period_tendsto_testedKernel {D : AdaptedInfraredCutoffData}
    {g : ℝ} (d : Disc D g) (a b : Bool) (X Y : Profile)
    (hφ : Continuous fun p : Momentum =>
      packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p))
    (hc : HasCompactSupport fun p : Momentum =>
      packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p)) :
    let φ := fun p : Momentum => packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
      packet8ProfileFourier Y ((packet7C3Parameters D).chart p)
    Tendsto (packet9UVScalarDFLim D g (labels a b X Y)) atTop
      (𝓝 (calibration D g a b * ∫ z, kernel d a b z * packet7C3WardUVPlaneTest 1 φ (-z))) := by
  intro φ
  let C (L : ℝ) := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
  let YL L := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b)
  let T L (z : Momentum) := packet7C3WardUVPeriodicTest 1 L φ (-z)
  let F (z : Momentum) := packet7C3WardUVPlaneTest 1 φ (-z)
  let U (L : ℝ) (j : ℕ) := (g : ℂ)^j * ∫ z in C L, YL L j z * T L z
  let V (j : ℕ) := (g : ℂ)^j * ∫ z, coeff d a b j z * F z
  have hEach (j : ℕ) : Tendsto (fun L => U L j) atTop (𝓝 (V j)) :=
    (packet8UV_cell_test_period_tendsto d a b j φ hφ hc).const_mul _
  let lift (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 L, le_max_left _ _⟩
  have hLift : Tendsto lift atTop atTop := tendsto_atTop.2 fun x =>
    (eventually_ge_atTop x.val).mono fun L hL => hL.trans (le_max_right _ _)
  obtain ⟨hT, hpt, B, hB, hb⟩ := packet7C3WardUVPeriodicTest_tendsto 1 φ hφ hc
  have hb' : ∀ᶠ L : ℝ in atTop, ∀ z, ‖T L z‖ ≤ B := by
    filter_upwards [hLift.eventually hb, eventually_ge_atTop (1 : ℝ)] with L h hL z
    simpa only [lift, max_eq_right hL] using h (-z)
  have hF (z : Momentum) : ‖F z‖ ≤ B := le_of_tendsto (hpt (-z)).norm
    (hb.mono fun L h => h (-z))
  have hFc : Continuous F := by
    let H (p : Momentum) := φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ)
    have hH : Integrable H := (hφ.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
    have hI : Continuous (fun y : Momentum => ∫ p, packet7C3WardUVFourierTest 1 φ p y) := by
      apply continuous_of_dominated (bound := fun p => ‖H p‖)
      · intro y
        exact (by fun_prop [packet7C3WardUVFourierTest] :
          Continuous (fun p => packet7C3WardUVFourierTest 1 φ p y)).aestronglyMeasurable
      · intro y
        exact .of_forall fun p => by
          rw [packet7C3WardUVFourierTest, norm_mul]
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      · exact hH.norm
      · exact .of_forall fun p => by fun_prop [packet7C3WardUVFourierTest]
    exact (hI.const_mul _).comp continuous_neg
  have hg := d.small.trans_le (min_le_left d.γ d.δ)
  have hγ := (abs_nonneg g).trans_lt hg
  let w := |g| / d.γ
  have hS : Summable (fun j : ℕ => (B * d.C) * w^j) :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg g) hγ.le) ((div_lt_one hγ).mpr hg)).mul_left _
  have hDom : ∀ᶠ L : ℝ in atTop, ∀ j, ‖U L j‖ ≤ (B * d.C) * w^j := by
    filter_upwards [(cofinal D).1, hb'] with L hSize h j
    have hi := integral_mul_norm_le_weightedMass D d.limits.1.le hB
      (div_nonneg d.C_pos.le (pow_nonneg hγ.le j)) (volume.restrict (C L))
      (YL L j) (T L) h (packet8UVYL_cell_orderMass_le d hSize a b j)
    unfold U
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  have hOuter := (tendsto_tsum_of_dominated_convergence hS hEach hDom).const_mul
    (calibration D g a b)
  rw [show (∑' j, V j) = ∫ z, kernel d a b z * F z from packet8UV_kernel_test_tsum d a b F hFc hB hF]
    at hOuter
  apply hOuter.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ), (cofinal D).1] with L hL hSize
  have h := (packet8UV_finite_tendsto_cellSum d hL hSize a b X Y hφ hc).limUnder_eq
  change calibration D g a b * (∑' j, U L j) = atTop.limUnder (finite D g (labels a b X Y) L)
  rw [h, ← tsum_mul_left]
  simp only [U, YL, T, C, φ, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
