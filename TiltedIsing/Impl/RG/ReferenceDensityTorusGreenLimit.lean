-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenRiemann
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Dyadic scale domination for the reference Green kernel

This module begins the scale-summed off-collision limit. The majorant
uses the uniform finite-torus shell estimate and its stretched-exponential scale dependence.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology
open scoped BigOperators

/-- The scalar dyadic envelope associated with a positive spatial separation. -/
noncomputable def referenceDensityDyadicGreenEnvelope (c d : ℝ) (h : ℤ) : ℝ :=
  (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * d))

private theorem referenceDensityDyadicGreenEnvelopeNat_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (2 : ℝ) ^ n * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n))) := by
  let f : ℕ → ℝ := fun n =>
    (2 : ℝ) ^ n * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n))
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((2 : ℝ) ^ n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hpow
  have hcoef : 0 < a * (Real.sqrt 2 - 1) :=
    mul_pos ha (sub_pos.mpr Real.one_lt_sqrt_two)
  have hratioLimit : Tendsto
      (fun n : ℕ => 2 * Real.exp
        (-(a * (Real.sqrt 2 - 1)) * Real.sqrt ((2 : ℝ) ^ n))) atTop (𝓝 0) := by
    have harg : Tendsto
        (fun n : ℕ => -(a * (Real.sqrt 2 - 1)) * Real.sqrt ((2 : ℝ) ^ n))
        atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (show -(a * (Real.sqrt 2 - 1)) < 0 by linarith)).2 hsqrt
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 2
  have hratio (n : ℕ) : ‖f (n + 1)‖ / ‖f n‖ =
      2 * Real.exp (-(a * (Real.sqrt 2 - 1)) * Real.sqrt ((2 : ℝ) ^ n)) := by
    have hn : 0 < (2 : ℝ) ^ n := by positivity
    have hroot : Real.sqrt ((2 : ℝ) ^ n * 2) =
        Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_comm _ _
    have hfpos (k : ℕ) : 0 < f k := by dsimp [f]; positivity
    rw [Real.norm_eq_abs, abs_of_pos (hfpos (n + 1)),
      Real.norm_eq_abs, abs_of_pos (hfpos n)]
    dsimp [f]
    rw [pow_succ]
    calc
      (2 : ℝ) ^ n * 2 * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n * 2)) /
          ((2 : ℝ) ^ n * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n))) =
        2 * (Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n * 2)) /
          Real.exp (-a * Real.sqrt ((2 : ℝ) ^ n))) := by
            field_simp [ne_of_gt hn]
      _ = 2 * Real.exp
          (-a * Real.sqrt ((2 : ℝ) ^ n * 2) - (-a * Real.sqrt ((2 : ℝ) ^ n))) := by
            rw [← Real.exp_sub]
      _ = 2 * Real.exp
          (-(a * (Real.sqrt 2 - 1)) * Real.sqrt ((2 : ℝ) ^ n)) := by
            rw [hroot]
            congr 2
            ring
  apply summable_of_ratio_test_tendsto_lt_one (by norm_num : (0 : ℝ) < 1)
    (Eventually.of_forall fun n => ne_of_gt (by positivity))
  refine hratioLimit.congr' ?_
  filter_upwards [] with n
  exact (hratio n).symm

/-- At every positive separation, the stretched-exponential scale majorant is summable over all
integer source scales. -/
theorem referenceDensityDyadicGreenEnvelope_summable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Summable (referenceDensityDyadicGreenEnvelope c d) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have h := referenceDensityDyadicGreenEnvelopeNat_summable (c * Real.sqrt d)
      (mul_pos hc (Real.sqrt_pos.mpr hd))
    refine h.congr fun n => ?_
    dsimp [referenceDensityDyadicGreenEnvelope]
    simp_rw [zpow_natCast]
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    ring_nf
  · refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
        (fun n => by
          unfold referenceDensityDyadicGreenEnvelope
          exact mul_nonneg (zpow_nonneg (by norm_num) _) (Real.exp_nonneg _))
        (fun n => ?_)
    have hscale : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      calc
        (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ (n : ℤ))⁻¹ := by rw [zpow_neg]
        _ = ((2 : ℝ) ^ n)⁻¹ := by norm_cast
        _ = (1 / 2 : ℝ) ^ n := by rw [one_div, ← inv_pow]
    simp_rw [referenceDensityDyadicGreenEnvelope, hscale]
    have hroot : 0 ≤ Real.sqrt ((1 / 2 : ℝ) ^ n * d) := by positivity
    have hexp : Real.exp (-c * Real.sqrt ((1 / 2 : ℝ) ^ n * d)) ≤ 1 := by
      apply (Real.exp_le_one_iff).2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.sqrt_nonneg _)
    have hscaleNN : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc
      (1 / 2 : ℝ) ^ n *
          Real.exp (-c * Real.sqrt ((1 / 2 : ℝ) ^ n * d)) ≤
        (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hexp hscaleNN
      _ = (1 / 2 : ℝ) ^ n := by ring

/-- The sum of the dyadic Gevrey envelope has the expected inverse-distance scaling. The proof
brackets the distance between two consecutive powers of two and shifts the integer scale index. -/
theorem referenceDensityDyadicGreenEnvelope_tsum_le_inv (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) :
    (∑' h : ℤ, referenceDensityDyadicGreenEnvelope c d h) ≤
      (2 / d) * ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 h := by
  let q : ℤ := Int.floor (Real.logb 2 d)
  have hqloReal : (q : ℝ) ≤ Real.logb 2 d := by
    dsimp [q]
    exact Int.floor_le _
  have hqhiReal : Real.logb 2 d < (q : ℝ) + 1 := by
    dsimp [q]
    exact Int.lt_floor_add_one _
  have hqlo : (2 : ℝ) ^ q ≤ d := by
    have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hd).mp hqloReal
    simpa only [Real.rpow_intCast] using h
  have hqhi : d < (2 : ℝ) ^ (q + 1) := by
    have h := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hd).mp hqhiReal
    have h' : d < (2 : ℝ) ^ ((↑(q + 1) : ℝ)) := by
      simpa only [Int.cast_add, Int.cast_one] using h
    change d < (2 : ℝ) ^ (q + 1)
    simpa only [Real.rpow_intCast] using h'
  have hshift : Summable (fun h : ℤ =>
      referenceDensityDyadicGreenEnvelope c 1 (h + q)) := by
    have hs := referenceDensityDyadicGreenEnvelope_summable c 1 hc (by norm_num)
    exact hs.comp_injective (fun a b hab => add_right_cancel hab)
  have hsumShift : (∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 (h + q)) =
      ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 h := by
    exact (Equiv.addRight q).tsum_eq (fun h => referenceDensityDyadicGreenEnvelope c 1 h)
  have hterm (h : ℤ) : referenceDensityDyadicGreenEnvelope c d h ≤
      (2 / d) * referenceDensityDyadicGreenEnvelope c 1 (h + q) := by
    have hp : 0 < (2 : ℝ) ^ h := zpow_pos (by norm_num) h
    have hqpos : 0 < (2 : ℝ) ^ q := zpow_pos (by norm_num) q
    have hpow : (2 : ℝ) ^ (h + q) = (2 : ℝ) ^ h * (2 : ℝ) ^ q := zpow_add₀ (by norm_num) _ _
    have hcoeff : (2 : ℝ) ^ h ≤ (2 / d) * (2 : ℝ) ^ (h + q) := by
      rw [hpow]
      have hfactor : 1 ≤ (2 / d) * (2 : ℝ) ^ q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        have hqhi' : d < 2 * (2 : ℝ) ^ q := by
          calc
            d < (2 : ℝ) ^ (q + 1) := hqhi
            _ = 2 * (2 : ℝ) ^ q := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
              ring
        linarith
      calc
        (2 : ℝ) ^ h = 1 * (2 : ℝ) ^ h := by ring
        _ ≤ ((2 / d) * (2 : ℝ) ^ q) * (2 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right hfactor hp.le
        _ = (2 / d) * ((2 : ℝ) ^ h * (2 : ℝ) ^ q) := by ring
    have hrad : (2 : ℝ) ^ (h + q) * 1 ≤ (2 : ℝ) ^ h * d := by
      rw [hpow]
      calc
        (2 : ℝ) ^ h * (2 : ℝ) ^ q * 1 = (2 : ℝ) ^ h * (2 : ℝ) ^ q := by ring
        _ ≤ (2 : ℝ) ^ h * d := mul_le_mul_of_nonneg_left hqlo hp.le
    have hroot : Real.sqrt ((2 : ℝ) ^ (h + q) * 1) ≤
        Real.sqrt ((2 : ℝ) ^ h * d) := Real.sqrt_le_sqrt hrad
    have hexp : Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * d)) ≤
        Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le)
    dsimp [referenceDensityDyadicGreenEnvelope]
    calc
      (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * d)) ≤
          (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1)) :=
        mul_le_mul_of_nonneg_left hexp (le_of_lt hp)
      _ ≤ (2 / d) * ((2 : ℝ) ^ (h + q) *
          Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1))) := by
        calc
          (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1)) ≤
              ((2 / d) * (2 : ℝ) ^ (h + q)) *
                Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1)) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
          _ = (2 / d) * ((2 : ℝ) ^ (h + q) *
              Real.exp (-c * Real.sqrt ((2 : ℝ) ^ (h + q) * 1))) := by rw [mul_assoc]
  have hmajor : Summable (fun h : ℤ => (2 / d) *
      referenceDensityDyadicGreenEnvelope c 1 (h + q)) := hshift.mul_left _
  have hle := (referenceDensityDyadicGreenEnvelope_summable c d hc hd).tsum_le_tsum
    hterm hmajor
  calc
    (∑' h : ℤ, referenceDensityDyadicGreenEnvelope c d h) ≤
        ∑' h : ℤ, (2 / d) * referenceDensityDyadicGreenEnvelope c 1 (h + q) := hle
    _ = (2 / d) * ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 (h + q) := tsum_mul_left
    _ = (2 / d) * ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 h := by rw [hsumShift]

/-- The full shifted-lattice Fourier sum for one torus shell, normalized by the torus area. -/
noncomputable def referenceDensityTorusFullShellKernel
    (L : ℝ) (hL : 0 < L) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑' k : ℤ × ℤ,
      referenceDensityShellPropagator L h chirality k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)

theorem referenceDensityTorusLinfDistance_nonneg (x : ℝ × ℝ) :
    0 ≤ referenceDensityTorusLinfDistance x := by
  unfold referenceDensityTorusLinfDistance
  exact (abs_nonneg x.1).trans (le_max_left _ _)

private noncomputable def referenceDensityGreenShellRetainedCutoff (h : ℤ) : ℕ :=
  (max h 0).toNat

private theorem referenceDensityGreenShellRetainedCutoff_ge (h : ℤ) :
    h ≤ (referenceDensityGreenShellRetainedCutoff h : ℤ) := by
  have hmax : 0 ≤ max h 0 := le_max_right _ _
  have hcast : ((max h 0).toNat : ℤ) = max h 0 := Int.toNat_of_nonneg hmax
  dsimp [referenceDensityGreenShellRetainedCutoff]
  rw [hcast]
  exact le_max_left _ _

/-- The unrestricted torus shell equals any finite retained shell above its support scale. -/
theorem referenceDensityTorusFullShellKernel_eq_finite
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (hN : h ≤ (N : ℤ))
    (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityTorusFullShellKernel L hL h chirality x =
      referenceDensityFiniteTorusShellKernel L hL N h chirality x := by
  unfold referenceDensityTorusFullShellKernel
  exact (referenceDensityFiniteTorusShellKernel_eq_full_tsum
    L hL N h hN chirality x).symm

/-- The full shifted-lattice shell inherits a scale-uniform torus off-collision bound. -/
theorem referenceDensityTorusFullShellKernel_offCollision_decay_uniform
    (chirality : Bool) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (hL : 0 < L) (h : ℤ) (x : ℝ × ℝ),
      |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖referenceDensityTorusFullShellKernel L hL h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp
          (-c * Real.sqrt ((2 : ℝ) ^ h * referenceDensityTorusLinfDistance x)) := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityFiniteTorusShellKernel_offCollision_decay_uniform chirality
  refine ⟨A, c, hA, hc, ?_⟩
  intro L hL hLpos h x hx₁ hx₂
  let N := referenceDensityGreenShellRetainedCutoff h
  have hN : h ≤ (N : ℤ) := by
    dsimp [N]
    exact referenceDensityGreenShellRetainedCutoff_ge h
  rw [referenceDensityTorusFullShellKernel_eq_finite L hLpos N h hN chirality x]
  exact hbound L hL hLpos N h hN x hx₁ hx₂

/-- The continuum Fourier integral of a fixed source-scale shell at the spatial point `x`. -/
noncomputable def referenceDensityContinuumShellKernel
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
    ∫ z in referenceDensityShellRiemannBox h,
      referenceDensityShellRiemannIntegrand h chirality x z

/-- The shell torus sizes used in the half-shifted Riemann sums tend to infinity. -/
theorem referenceDensityShellRiemannTorusSize_tendsto_atTop :
    Tendsto referenceDensityShellRiemannTorusSize atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun n : ℕ =>
      (2 * Real.pi) * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).2 hnat
  change Tendsto (fun n : ℕ =>
    2 * Real.pi * (((n + 1 : ℕ) : ℝ))) atTop atTop
  convert hscale using 1 <;> ext n <;> simp [Nat.cast_add] <;> ring

/-- At a fixed source scale and fixed spatial lift, the unrestricted torus shell converges to its
half-shifted continuum Fourier integral as the torus grows. -/
theorem referenceDensityTorusFullShellKernel_tendsto_continuum
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Tendsto (fun n : ℕ => referenceDensityTorusFullShellKernel
      (referenceDensityShellRiemannTorusSize n)
      (referenceDensityShellRiemannTorusSize_pos n) h chirality x)
      atTop (𝓝 (referenceDensityContinuumShellKernel h chirality x)) := by
  let N := referenceDensityGreenShellRetainedCutoff h
  have hN : h ≤ (N : ℤ) := by
    dsimp [N]
    exact referenceDensityGreenShellRetainedCutoff_ge h
  have hfinite := referenceDensityFiniteTorusShellKernel_tendsto_halfShiftedIntegral
    N h hN chirality x
  have hEq (n : ℕ) : referenceDensityTorusFullShellKernel
      (referenceDensityShellRiemannTorusSize n)
      (referenceDensityShellRiemannTorusSize_pos n) h chirality x =
      referenceDensityFiniteTorusShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) N h chirality x :=
    referenceDensityTorusFullShellKernel_eq_finite
      _ (referenceDensityShellRiemannTorusSize_pos n) N h hN chirality x
  exact Tendsto.congr' (Eventually.of_forall fun n => (hEq n).symm)
    (by simpa [referenceDensityContinuumShellKernel] using hfinite)

/-- Passing the uniform torus estimate through the fixed-shell Riemann limit gives the same
stretched-exponential bound for every continuum shell away from the collision. -/
theorem referenceDensityContinuumShellKernel_offCollision_decay_uniform
    (chirality : Bool) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ h (x : ℝ × ℝ), x ≠ (0, 0) →
      ‖referenceDensityContinuumShellKernel h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp
          (-c * Real.sqrt ((2 : ℝ) ^ h * referenceDensityTorusLinfDistance x)) := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityTorusFullShellKernel_offCollision_decay_uniform chirality
  refine ⟨A, c, hA, hc, ?_⟩
  intro h x hx
  let d := referenceDensityTorusLinfDistance x
  have hd : 0 < d := by
    by_contra hnot
    have hzero : d = 0 := le_antisymm (le_of_not_gt hnot)
      (referenceDensityTorusLinfDistance_nonneg x)
    have hx₁le : |x.1| ≤ d := by dsimp [d]; exact le_max_left _ _
    have hx₂le : |x.2| ≤ d := by dsimp [d]; exact le_max_right _ _
    have hx₁ : x.1 = 0 := abs_eq_zero.mp (by rw [hzero] at hx₁le; exact le_antisymm hx₁le (abs_nonneg _))
    have hx₂ : x.2 = 0 := abs_eq_zero.mp (by rw [hzero] at hx₂le; exact le_antisymm hx₂le (abs_nonneg _))
    exact hx (Prod.ext hx₁ hx₂)
  have hlim := referenceDensityTorusFullShellKernel_tendsto_continuum h chirality x
  have hnormlim : Tendsto (fun n : ℕ => ‖referenceDensityTorusFullShellKernel
      (referenceDensityShellRiemannTorusSize n)
      (referenceDensityShellRiemannTorusSize_pos n) h chirality x‖)
      atTop (𝓝 ‖referenceDensityContinuumShellKernel h chirality x‖) :=
    (continuous_norm.tendsto _).comp hlim
  let hthreshold := max 1 (max (2 * |x.1|) (2 * |x.2|))
  have heventually := (referenceDensityShellRiemannTorusSize_tendsto_atTop.eventually_ge_atTop
    hthreshold)
  have hboundEventually : ∀ᶠ n : ℕ in atTop,
      ‖referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * d)) := by
    filter_upwards [heventually] with n hn
    have hnear : 1 ≤ referenceDensityShellRiemannTorusSize n ∧
        2 * |x.1| ≤ referenceDensityShellRiemannTorusSize n ∧
        2 * |x.2| ≤ referenceDensityShellRiemannTorusSize n := by
      simpa [hthreshold] using hn
    rcases hnear with ⟨hL, hcoord₁, hcoord₂⟩
    have hx₁ : |x.1| ≤ referenceDensityShellRiemannTorusSize n / 2 := by
      linarith
    have hx₂ : |x.2| ≤ referenceDensityShellRiemannTorusSize n / 2 := by
      linarith
    exact hbound _ hL (referenceDensityShellRiemannTorusSize_pos n) h x hx₁ hx₂
  have hle := le_of_tendsto hnormlim hboundEventually
  simpa [d] using hle

/-- The scale-summed planar Green kernel defined by the absolutely convergent continuum shell
series away from the collision. -/
noncomputable def referenceDensityContinuumGreenKernel
    (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' h : ℤ, referenceDensityContinuumShellKernel h chirality x

/-- The continuum shell series is absolutely summable at every non-collision point. -/
theorem referenceDensityContinuumGreenKernel_summable
    (chirality : Bool) (x : ℝ × ℝ) (hx : x ≠ (0, 0)) :
    Summable (fun h : ℤ => referenceDensityContinuumShellKernel h chirality x) := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityContinuumShellKernel_offCollision_decay_uniform chirality
  have hd : 0 < referenceDensityTorusLinfDistance x := by
    by_contra hnot
    have hzero : referenceDensityTorusLinfDistance x = 0 := le_antisymm
      (le_of_not_gt hnot) (referenceDensityTorusLinfDistance_nonneg x)
    have hx₁le : |x.1| ≤ referenceDensityTorusLinfDistance x := le_max_left _ _
    have hx₂le : |x.2| ≤ referenceDensityTorusLinfDistance x := le_max_right _ _
    have hx₁ : x.1 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₁le; exact le_antisymm hx₁le (abs_nonneg _))
    have hx₂ : x.2 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₂le; exact le_antisymm hx₂le (abs_nonneg _))
    exact hx (Prod.ext hx₁ hx₂)
  have hs := referenceDensityDyadicGreenEnvelope_summable c
    (referenceDensityTorusLinfDistance x) hc hd
  have hmajor : Summable (fun h : ℤ => A *
      referenceDensityDyadicGreenEnvelope c (referenceDensityTorusLinfDistance x) h) :=
    hs.mul_left A
  exact hmajor.of_norm_bounded (fun h => by
    simpa [referenceDensityDyadicGreenEnvelope, mul_assoc] using hbound h x hx)

/-- The continuum Green kernel has the inverse-distance envelope on the plane. The distance here
is the max norm; in dimension two this is equivalent to the Euclidean distance. -/
theorem referenceDensityContinuumGreenKernel_norm_le_invDistance
    (chirality : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ × ℝ), x ≠ (0, 0) →
      ‖referenceDensityContinuumGreenKernel chirality x‖ ≤
        K / referenceDensityTorusLinfDistance x := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityContinuumShellKernel_offCollision_decay_uniform chirality
  let S : ℝ := ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c 1 h
  have hSsummable := referenceDensityDyadicGreenEnvelope_summable c 1 hc (by norm_num)
  have hSnonneg : 0 ≤ S := by
    apply tsum_nonneg
    intro h
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (Real.exp_nonneg _)
  let K : ℝ := 2 * A * (1 + S)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hd : 0 < referenceDensityTorusLinfDistance x := by
    by_contra hnot
    have hzero : referenceDensityTorusLinfDistance x = 0 := le_antisymm
      (le_of_not_gt hnot) (referenceDensityTorusLinfDistance_nonneg x)
    have hx₁le : |x.1| ≤ referenceDensityTorusLinfDistance x := le_max_left _ _
    have hx₂le : |x.2| ≤ referenceDensityTorusLinfDistance x := le_max_right _ _
    have hx₁ : x.1 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₁le; exact le_antisymm hx₁le (abs_nonneg _))
    have hx₂ : x.2 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₂le; exact le_antisymm hx₂le (abs_nonneg _))
    exact hx (Prod.ext hx₁ hx₂)
  let d := referenceDensityTorusLinfDistance x
  have hEd := referenceDensityDyadicGreenEnvelope_summable c d hc hd
  have hAd : Summable (fun h : ℤ => A * referenceDensityDyadicGreenEnvelope c d h) :=
    hEd.mul_left A
  have hshellSummable := referenceDensityContinuumGreenKernel_summable chirality x hx
  have hnormSummable : Summable (fun h : ℤ =>
      ‖referenceDensityContinuumShellKernel h chirality x‖) := hshellSummable.norm
  have hterm (h : ℤ) : ‖referenceDensityContinuumShellKernel h chirality x‖ ≤
      A * referenceDensityDyadicGreenEnvelope c d h := by
    simpa [referenceDensityDyadicGreenEnvelope, d, mul_assoc] using hbound h x hx
  have hnormSum : (∑' h : ℤ, ‖referenceDensityContinuumShellKernel h chirality x‖) ≤
      A * ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c d h := by
    calc
      _ ≤ ∑' h : ℤ, A * referenceDensityDyadicGreenEnvelope c d h :=
        hnormSummable.tsum_le_tsum hterm hAd
      _ = _ := tsum_mul_left
  have hscale := referenceDensityDyadicGreenEnvelope_tsum_le_inv c d hc hd
  have hSle : ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c d h ≤
      (2 / d) * (1 + S) := by
    calc
      _ ≤ (2 / d) * S := by simpa [S] using hscale
      _ ≤ (2 / d) * (1 + S) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hkernel : ‖referenceDensityContinuumGreenKernel chirality x‖ ≤
      A * ((2 / d) * (1 + S)) := by
    calc
      _ = ‖∑' h : ℤ, referenceDensityContinuumShellKernel h chirality x‖ := rfl
      _ ≤ ∑' h : ℤ, ‖referenceDensityContinuumShellKernel h chirality x‖ :=
        norm_tsum_le_tsum_norm hnormSummable
      _ ≤ A * ∑' h : ℤ, referenceDensityDyadicGreenEnvelope c d h := hnormSum
      _ ≤ A * ((2 / d) * (1 + S)) :=
        mul_le_mul_of_nonneg_left hSle hA.le
  have hfinal : A * ((2 / d) * (1 + S)) = K / d := by
    dsimp [K]
    field_simp
  simpa [d, hfinal] using hkernel

/-- The unrestricted torus Green kernel obtained by summing all source-scale shells. -/
noncomputable def referenceDensityTorusGreenScaleSum
    (L : ℝ) (hL : 0 < L) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' h : ℤ, referenceDensityTorusFullShellKernel L hL h chirality x

/-- Summing the fixed-shell Riemann limits is justified off the collision by the uniform
stretched-exponential torus bound. This is the pointwise Green-kernel limit, expressed along the canonical growing torus sequence. -/
theorem referenceDensityTorusGreenScaleSum_tendsto_continuum
    (chirality : Bool) (x : ℝ × ℝ) (hx : x ≠ (0, 0)) :
    Tendsto
      (fun n : ℕ => referenceDensityTorusGreenScaleSum
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) chirality x)
      atTop (𝓝 (referenceDensityContinuumGreenKernel chirality x)) := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityTorusFullShellKernel_offCollision_decay_uniform chirality
  have hd : 0 < referenceDensityTorusLinfDistance x := by
    by_contra hnot
    have hzero : referenceDensityTorusLinfDistance x = 0 := le_antisymm
      (le_of_not_gt hnot) (referenceDensityTorusLinfDistance_nonneg x)
    have hx₁le : |x.1| ≤ referenceDensityTorusLinfDistance x := le_max_left _ _
    have hx₂le : |x.2| ≤ referenceDensityTorusLinfDistance x := le_max_right _ _
    have hx₁ : x.1 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₁le; exact le_antisymm hx₁le (abs_nonneg _))
    have hx₂ : x.2 = 0 := abs_eq_zero.mp
      (by rw [hzero] at hx₂le; exact le_antisymm hx₂le (abs_nonneg _))
    exact hx (Prod.ext hx₁ hx₂)
  let d := referenceDensityTorusLinfDistance x
  have hs := referenceDensityDyadicGreenEnvelope_summable c d hc hd
  have hmajor : Summable (fun h : ℤ => A *
      referenceDensityDyadicGreenEnvelope c d h) := hs.mul_left A
  have hpoint (h : ℤ) : Tendsto
      (fun n : ℕ => referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality x)
      atTop (𝓝 (referenceDensityContinuumShellKernel h chirality x)) :=
    referenceDensityTorusFullShellKernel_tendsto_continuum h chirality x
  let threshold := max 1 (max (2 * |x.1|) (2 * |x.2|))
  have hsize := referenceDensityShellRiemannTorusSize_tendsto_atTop
  have hthreshold : ∀ᶠ n : ℕ in atTop,
      threshold ≤ referenceDensityShellRiemannTorusSize n :=
    hsize.eventually_ge_atTop threshold
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ h : ℤ,
      ‖referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality x‖ ≤
        A * referenceDensityDyadicGreenEnvelope c d h := by
    filter_upwards [hthreshold] with n hn
    have hnear : 1 ≤ referenceDensityShellRiemannTorusSize n ∧
        2 * |x.1| ≤ referenceDensityShellRiemannTorusSize n ∧
        2 * |x.2| ≤ referenceDensityShellRiemannTorusSize n := by
      dsimp [threshold] at hn
      refine ⟨le_trans (le_max_left _ _) hn, ?_, ?_⟩
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    rcases hnear with ⟨hL, hcoord₁, hcoord₂⟩
    have hx₁ : |x.1| ≤ referenceDensityShellRiemannTorusSize n / 2 := by
      linarith
    have hx₂ : |x.2| ≤ referenceDensityShellRiemannTorusSize n / 2 := by
      linarith
    intro h
    have hb := hbound _ hL (referenceDensityShellRiemannTorusSize_pos n)
      h x hx₁ hx₂
    simpa [referenceDensityDyadicGreenEnvelope, d, mul_assoc] using hb
  change Tendsto (fun n : ℕ => ∑' h : ℤ,
      referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality x)
    atTop (𝓝 (∑' h : ℤ, referenceDensityContinuumShellKernel h chirality x))
  simpa only [referenceDensityTorusGreenScaleSum, referenceDensityContinuumGreenKernel] using
    tendsto_tsum_of_dominated_convergence hmajor hpoint hdom

end TiltedIsing.Impl.RG
