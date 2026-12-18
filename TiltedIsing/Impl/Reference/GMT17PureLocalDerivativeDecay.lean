-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativePropagator
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-!
# Spatial moments of the derivative shell

At unit scale the derivative label is a polynomial multiplier of the
smooth annular shell. The geometric expansion in the normalization ratio
gives a common decay constant on a small disc. Dilation and the image
identity transfer it to tree-line rows at arbitrary scale.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

private theorem contDiff_derivativeMomentum (a : Fin 3) :
    ContDiff ℝ ∞ (derivativeMomentum a) := by
  unfold derivativeMomentum
  split_ifs
  · exact contDiff_const
  · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
  · exact Complex.ofRealCLM.contDiff.comp contDiff_snd

private noncomputable def derivativePower (P : GMT20Parameters) (c0 : ℝ) (w : ℤˣ)
    (a : Fin 3) (n : ℕ) (q : ℝ × ℝ) : ℂ :=
  derivativeMomentum a q * P.powerMultiplier c0 0 n w q

private theorem contDiff_derivativePower (hc : 0 < c0) (w : ℤˣ) (a : Fin 3) (n : ℕ) :
    ContDiff ℝ ∞ (derivativePower P c0 w a n) :=
  (contDiff_derivativeMomentum a).mul (P.contDiff_powerMultiplier c0 hc 0 n w)

private theorem planarDerivativePower_decay (hc : 0 < c0) (w : ℤˣ) (a : Fin 3) (p : ℕ) :
    ∃ K B : ℝ, 0 ≤ K ∧ 1 ≤ B ∧ ∀ n y,
      ‖shellInverseFourierInterpolation (derivativePower P c0 w a n) y‖ *
        ((1 + |y.1|) ^ p * (1 + |y.2|) ^ p) ≤ K * B ^ n := by
  let m : ℝ × ℝ → ℂ := derivativePower P c0 w a 0
  have hm : ContDiff ℝ ∞ m := contDiff_derivativePower P c0 hc w a 0
  have hms : HasCompactSupport m :=
    (P.hasCompactSupport_powerMultiplier c0 hc 0 0 w).mul_left
  obtain ⟨A, hA, hbdA⟩ := hms.exists_bound_iteratedFDeriv hm (2 * p)
  obtain ⟨B₀, _, hbdB⟩ := (P.hasCompactSupport_irCutoff_complex c0 hc).exists_bound_iteratedFDeriv
    (P.contDiff_irCutoff_complex c0 hc 0) (2 * p)
  let B := 2 ^ (2 * p) * max 1 B₀
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  let V := volume.real (Metric.closedBall (0 : ℝ × ℝ) c0)
  let c : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * (4 ^ p * (1 + 2 * (4 * Real.pi) ^ (2 * p)))
  have hcd n : HasCompactSupport (derivativePower P c0 w a n) :=
    (P.hasCompactSupport_powerMultiplier c0 hc 0 n w).mul_left
  have hf n : derivativePower P c0 w a n = fun q => m q * (P.irCutoff c0 0 q : ℂ) ^ n := by
    funext q
    simp [derivativePower, P.powerMultiplier_eq_mul, m, mul_assoc]
  have hder (n i : ℕ) (hi : i ≤ 2 * p) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ i (derivativePower P c0 w a n) y‖ ≤ (2 ^ (2 * p) * A) * B ^ n := by
    rw [hf]
    have hpow := iteratedFDeriv_pow_bound (P.contDiff_irCutoff_complex c0 hc 0)
      (le_max_left (1 : ℝ) B₀) (fun i hi q => (hbdB i hi q).trans (le_max_right _ _)) n
    refine (iteratedFDeriv_mul_bound hm ((P.contDiff_irCutoff_complex c0 hc 0).pow n)
      hA (by positivity) hbdA hpow i hi y).trans (le_of_eq ?_)
    ring
  refine ⟨c * ((2 * p + 1) * (2 ^ (2 * p) * A * V)), B, by positivity, hB, fun n y => ?_⟩
  refine (planar_decay_pow_le (contDiff_derivativePower P c0 hc w a n) (hcd n) p y).trans ?_
  have hint : ∀ i ∈ Finset.range (2 * p + 1),
      ∫ u, ‖iteratedFDeriv ℝ i (derivativePower P c0 w a n) u‖ ≤
        ((2 ^ (2 * p) * A) * B ^ n) * V := by
    intro i hi
    exact integral_norm_iteratedFDeriv_le
      (fun u hu => by
        rw [derivativePower, P.powerMultiplier_eq_zero_of_norm c0 hc 0 n w hu, mul_zero])
      i (hder n i (by have := Finset.mem_range.mp hi; omega))
  have hsum := Finset.sum_le_sum hint
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc _ ≤ c * (((2 * p + 1 : ℕ) : ℝ) * (((2 ^ (2 * p) * A) * B ^ n) * V)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by push_cast; ring

private theorem hasSum_planarDerivative (hc : 0 < c0) {z : ℂ} (hz : ‖z‖ < 1)
    (w : ℤˣ) (a : Fin 3) (y : ℝ × ℝ) :
    HasSum (fun n => (1 + z) * ((-z) ^ n *
      shellInverseFourierInterpolation (derivativePower P c0 w a n) y))
      (shellInverseFourierInterpolation
        (fun q => derivativeMomentum a q * P.shellMultiplier c0 0 z w q) y) := by
  let e (q : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing q y : ℂ))
  have he : Continuous e := by unfold e momentumPairing; fun_prop
  have he1 (q : ℝ × ℝ) : ‖e q‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let m (q : ℝ × ℝ) := derivativeMomentum a q * P.shellMultiplier c0 0 0 w q
  have hmc : Continuous m := (contDiff_derivativeMomentum a).continuous.mul
    (P.contDiff_shellMultiplier c0 hc 0 (by simp) w).continuous
  have hms : HasCompactSupport m := (P.hasCompactSupport_shellMultiplier c0 hc 0 0 w).mul_left
  let F (n : ℕ) (q : ℝ × ℝ) := (1 + z) * (-z) ^ n * (derivativePower P c0 w a n q * e q)
  have hint := hasSum_integral_of_dominated_convergence (μ := volume.prod volume)
    (F := F) (f := fun q => (derivativeMomentum a q * P.shellMultiplier c0 0 z w q) * e q)
    (fun n q => ‖1 + z‖ * ‖z‖ ^ n * ‖m q‖)
    (fun n => (continuous_const.mul ((contDiff_derivativePower P c0 hc w a n).continuous.mul he)
      : Continuous (F n)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun q => by
      simp only [F, derivativePower, m, norm_mul, norm_pow, norm_neg, he1, mul_one]
      gcongr
      exact P.norm_powerMultiplier_le c0 0 n w q)
    (Filter.Eventually.of_forall fun q =>
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖1 + z‖).mul_right ‖m q‖)
    (by
      have heq : (fun q => ∑' n, ‖1 + z‖ * ‖z‖ ^ n * ‖m q‖) =
          fun q => (‖1 + z‖ * (1 - ‖z‖)⁻¹) * ‖m q‖ := by
        funext q
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]
      rw [heq]
      exact (hmc.norm.integrable_of_hasCompactSupport hms.norm).const_mul _)
    (Filter.Eventually.of_forall fun q => by
      have h := ((P.hasSum_shellMultiplier c0 0 hz w q).mul_left (derivativeMomentum a q)).mul_right (e q)
      convert h using 1
      funext n
      simp only [F, derivativePower]
      ring)
  have h := hint.const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  convert h using 1
  · funext n
    simp only [shellInverseFourierInterpolation, F, e]
    rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
    ring
  · rfl

/-- Uniform polynomial decay of the unit-scale planar derivative shell. The constants are
chosen before the ratio (z) is quantified. -/
theorem norm_planarDerivative_le (hc : 0 < c0) (w : ℤˣ) (a : Fin 3) (p : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation
        (fun q => derivativeMomentum a q * P.shellMultiplier c0 0 z w q) y‖ *
        ((1 + |y.1|) ^ p * (1 + |y.2|) ^ p) ≤ K := by
  obtain ⟨K, B, hK, hB, hpow⟩ := planarDerivativePower_decay P c0 hc w a p
  refine ⟨1 / (2 * B), 3 * K, by positivity, ?_, by positivity, fun z hz y => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  let W := (1 + |y.1|) ^ p * (1 + |y.2|) ^ p
  have hW : 0 < W := by dsimp [W]; positivity
  have h n : ‖shellInverseFourierInterpolation (derivativePower P c0 w a n) y‖ ≤
      (K / W) * B ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW]
    exact hpow n y
  have hb := norm_le_of_hasSum_geometric hB hz (hasSum_planarDerivative P c0 hc hz1 w a y) h
  exact (mul_le_mul_of_nonneg_right hb hW.le).trans_eq (by field_simp)

end TiltedIsing.Impl.Reference.GMT20Parameters
