-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
public import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-!
# Scale-uniform single-scale multipliers: dilation, expansion in the absorbed ratio, and planar
decay with explicit constants

Sub-step (5) of the construction lemma needs the single-scale propagators of every
scale `h = -k` with constants UNIFORM in `k` and in the absorbed ratio `z` (GMT17 §6.1, A. Giuliani,
V. Mastropietro, F. L. Toninelli, arXiv:1406.7710, the scale-`h` propagator bound
`|g^{(h)}(x)| ≤ C_N 2^{h}(1+2^{h}|x|)^{-N}`; BM04 (2.32)–(2.38), G. Benfatto, V. Mastropietro,
arXiv:cond-mat/0303319, for the absorbed shell). This file provides the multiplier side:

* the cutoffs are dilations of the scale-`0` ones, `χ̄_k(q) = χ̄_0(2^k q)`, `f_k(q) = f_0(2^k q)`,
 and the symbol is linear, `D̄_ω(M(aq)) = a D̄_ω(Mq)`;
* the absorbed multiplier `f_k(1+z)/((1+zχ̄_k)D̄_ω)` is the geometric series
 `Σ_n (1+z)(-z)ⁿ m_{k,n}` with the POWER multipliers `m_{k,n} = f_k χ̄_kⁿ / D̄_ω`
 (`|zχ̄_k| ≤ ‖z‖ < 1`), and `m_{k,n}(q) = 2^k m_{0,n}(2^k q)`;
* the derivatives of `m_{0,n}` grow at most geometrically in `n` (Leibniz), hence, by the explicit
 integration-by-parts constant, so does the planar decay constant of `m_{0,n}`;
* the planar transform obeys `(a m(a·))^∨(y) = a⁻¹ m^∨(a⁻¹y)` (change of variables).

The torus side (image sums, `z`-summation) is `GMT17PureLocalScaleUniformTorus`.

## Statement

* `planar_decay_pow_le` (PROVEN): `m` smooth, compactly supported ⇒ for all `q`, `y`,
 `‖m^∨(y)‖ (1+|y₁|)^q (1+|y₂|)^q ≤ (2π)^{-2} 4^q (1+2(4π)^{2q}) Σ_{p ≤ 2q} ∫ ‖Dᵖm‖`.
* `integral_norm_iteratedFDeriv_le` (PROVEN): `m = 0` off the closed ball of radius `R`, `‖Dᵖm‖ ≤ S`
 ⇒ `∫ ‖Dᵖm‖ ≤ S · vol(B_R)`.
* `iteratedFDeriv_mul_bound`, `iteratedFDeriv_pow_bound` (PROVEN): Leibniz bounds; derivatives of
 `gⁿ` up to order `p` are `≤ (2^p B)ⁿ` if those of `g` are `≤ B`, `B ≥ 1`.
* `shellInverseFourierInterpolation_scale` (PROVEN): `a > 0` ⇒
 `(a m(a·))^∨(y) = a⁻¹ m^∨(a⁻¹ y)`.
* `GMT20Parameters.powerMultiplier_scale`, `hasSum_shellMultiplier`, `hasSum_positionPropagator`
 (PROVEN; the last two for `‖z‖ < 1`): dilation and geometric expansion, at the multiplier and at
 the torus propagator (`powerPropagator`).
* `GMT20Parameters.exists_powerMultiplier_bound` (PROVEN, premise `0 < c₀`): for every order `p`
 there are `A ≥ 0`, `B ≥ 1` with `‖Dⁱ m_{0,n}‖ ≤ A Bⁿ` for all `n`, `ω`, `i ≤ p`.
* `GMT20Parameters.planarPower_decay` (PROVEN, premise `0 < c₀`): for every `q` there are `K ≥ 0`,
 `B ≥ 1` with `‖m_{0,n}^∨(y)‖ (1+|y₁|)^q (1+|y₂|)^q ≤ K Bⁿ` for all `n`, `ω`, `y`.
* `GMT20Parameters.planarPower_scale` (PROVEN): `m_{k,n}^∨(y) = 2^{-k} m_{0,n}^∨(2^{-k} y)`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-! ### Explicit planar decay -/

theorem one_add_pow_mul_le_four_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (1 + a) ^ q * (1 + b) ^ q ≤ 4 ^ q * (1 + a ^ (2 * q) + b ^ (2 * q)) := by
  set M := max a b
  have hM : 0 ≤ M := le_trans ha (le_max_left _ _)
  have h1 : (1 + a) * (1 + b) ≤ (1 + M) ^ 2 := by
    have := le_max_left a b
    have := le_max_right a b
    nlinarith
  have h2 : 1 + M ≤ 2 * max 1 M := by
    have := le_max_left 1 M
    have := le_max_right 1 M
    linarith
  have h3 : max 1 M ^ (2 * q) ≤ 1 + a ^ (2 * q) + b ^ (2 * q) := by
    have ha' : 0 ≤ a ^ (2 * q) := by positivity
    have hb' : 0 ≤ b ^ (2 * q) := by positivity
    rcases max_choice 1 M with h | h <;> rw [h]
    · simp; linarith
    · rcases max_choice a b with h' | h' <;> simp only [M, h'] <;> linarith
  calc (1 + a) ^ q * (1 + b) ^ q = ((1 + a) * (1 + b)) ^ q := (mul_pow _ _ _).symm
    _ ≤ ((1 + M) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h1 q
    _ ≤ ((2 * max 1 M) ^ 2) ^ q := by gcongr
    _ = 4 ^ q * max 1 M ^ (2 * q) := by
      rw [mul_pow, pow_mul (max 1 M) 2 q, mul_pow]; norm_num
    _ ≤ 4 ^ q * (1 + a ^ (2 * q) + b ^ (2 * q)) := by gcongr

/-- **Planar decay with an explicit constant** (PROVEN): the constant of
`planar_decay_pow_of_contDiff` is `c_q Σ_{p ≤ 2q} ∫ ‖Dᵖ m‖`. -/
theorem planar_decay_pow_le {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m) (hcs : HasCompactSupport m)
    (q : ℕ) (y : ℝ × ℝ) :
    ‖shellInverseFourierInterpolation m y‖ * ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q) ≤
      ((2 * Real.pi) ^ 2)⁻¹ * (4 ^ q * (1 + 2 * (4 * Real.pi) ^ (2 * q))) *
        ∑ p ∈ Finset.range (2 * q + 1), ∫ u, ‖iteratedFDeriv ℝ p m u‖ := by
  have hderiv : ∀ k : ℕ, Integrable (fun u => ‖iteratedFDeriv ℝ k m u‖)
      (volume : Measure (ℝ × ℝ)) := fun k =>
    ((hm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
      (hcs.iteratedFDeriv k).norm
  set S := ∑ p ∈ Finset.range (2 * q + 1), ∫ u, ‖iteratedFDeriv ℝ p m u‖ with hS
  set F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ m
  have hI : ∀ p, 0 ≤ ∫ u, ‖iteratedFDeriv ℝ p m u‖ := fun p =>
    integral_nonneg fun _ => norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => hI p
  have hb (n : ℕ) (hn : n ≤ 2 * q) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) (w' : ℝ × ℝ) :
      |(momentumPairingCLM v) w'| ^ n * ‖F w'‖ ≤ 2 ^ n * S := by
    have h := fourierIteratedIntegrationByPartsBound m n hm hderiv v w'
    rw [norm_iteratedFDeriv_zero] at h
    refine h.trans ?_
    rw [Finset.sum_product, Finset.sum_range_one]
    simp only [pow_zero, one_mul, mul_one, mul_zero, zero_add]
    have hsub : ∑ p ∈ Finset.range (n + 1), ∫ u, ‖iteratedFDeriv ℝ p m u‖ ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun p _ _ => hI p)
    have hvn : ‖v‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
    have h0 : 0 ≤ ∑ p ∈ Finset.range (n + 1), ∫ u, ‖iteratedFDeriv ℝ p m u‖ :=
      Finset.sum_nonneg fun p _ => hI p
    calc ‖v‖ ^ n * 2 ^ n * ∑ p ∈ Finset.range (n + 1), ∫ u, ‖iteratedFDeriv ℝ p m u‖
        ≤ 1 * 2 ^ n * S := by gcongr
      _ = 2 ^ n * S := by ring
  have hv10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hv01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hpi : 0 < 2 * Real.pi := by positivity
  set w' : ℝ × ℝ := (-y.1 / (2 * Real.pi), -y.2 / (2 * Real.pi))
  have hG : ‖shellInverseFourierInterpolation m y‖ = ((2 * Real.pi) ^ 2)⁻¹ * ‖F w'‖ := by
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have h1 : |y.1| = 2 * Real.pi * |w'.1| := by
    simp only [w', abs_div, abs_neg, abs_of_pos hpi]; field_simp
  have h2 : |y.2| = 2 * Real.pi * |w'.2| := by
    simp only [w', abs_div, abs_neg, abs_of_pos hpi]; field_simp
  have e1 : |(momentumPairingCLM (1, 0)) w'| = |w'.1| := by
    rw [momentumPairingCLM_apply]; simp [momentumPairing]
  have e2 : |(momentumPairingCLM (0, 1)) w'| = |w'.2| := by
    rw [momentumPairingCLM_apply]; simp [momentumPairing]
  have k0 := hb 0 (Nat.zero_le _) (1, 0) hv10 w'
  have k1 := hb (2 * q) le_rfl (1, 0) hv10 w'
  have k2 := hb (2 * q) le_rfl (0, 1) hv01 w'
  rw [e1] at k1
  rw [e2] at k2
  simp only [pow_zero, one_mul] at k0
  have hpoly := one_add_pow_mul_le_four_pow |y.1| |y.2| (abs_nonneg _) (abs_nonneg _) q
  have ha : |y.1| ^ (2 * q) * ‖F w'‖ ≤ (2 * Real.pi) ^ (2 * q) * (2 ^ (2 * q) * S) := by
    rw [h1, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k1 (by positivity)
  have hb' : |y.2| ^ (2 * q) * ‖F w'‖ ≤ (2 * Real.pi) ^ (2 * q) * (2 ^ (2 * q) * S) := by
    rw [h2, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have h4 : (2 * Real.pi) ^ (2 * q) * 2 ^ (2 * q) = (4 * Real.pi) ^ (2 * q) := by
    rw [← mul_pow]; ring_nf
  rw [hG, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖F w'‖ * ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q)
      ≤ ‖F w'‖ * (4 ^ q * (1 + |y.1| ^ (2 * q) + |y.2| ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 4 ^ q * (‖F w'‖ + |y.1| ^ (2 * q) * ‖F w'‖ + |y.2| ^ (2 * q) * ‖F w'‖) := by ring
    _ ≤ 4 ^ q * (S + (2 * Real.pi) ^ (2 * q) * (2 ^ (2 * q) * S) +
          (2 * Real.pi) ^ (2 * q) * (2 ^ (2 * q) * S)) := by gcongr
    _ = 4 ^ q * (1 + 2 * ((2 * Real.pi) ^ (2 * q) * 2 ^ (2 * q))) * S := by ring
    _ = 4 ^ q * (1 + 2 * (4 * Real.pi) ^ (2 * q)) * S := by rw [h4]

/-- The integral of a derivative of a multiplier supported in the closed ball of radius `R` is
bounded by its supremum times the volume of the ball (PROVEN). -/
theorem integral_norm_iteratedFDeriv_le {m : ℝ × ℝ → ℂ} {R : ℝ}
    (hsupp : ∀ u, R < ‖u‖ → m u = 0) (p : ℕ) {S : ℝ}
    (hS : ∀ u, ‖iteratedFDeriv ℝ p m u‖ ≤ S) :
    ∫ u, ‖iteratedFDeriv ℝ p m u‖ ≤ S * volume.real (Metric.closedBall (0 : ℝ × ℝ) R) := by
  have hts : tsupport m ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    refine closure_minimal (fun u hu => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hu (hsupp u (lt_of_not_ge h))
  have hzero : ∀ u ∉ Metric.closedBall (0 : ℝ × ℝ) R, ‖iteratedFDeriv ℝ p m u‖ = 0 := by
    intro u hu
    have : u ∉ Function.support (iteratedFDeriv ℝ p m) := fun h =>
      hu (hts (support_iteratedFDeriv_subset p h))
    rw [Function.notMem_support] at this
    rw [this, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hfin : volume (Metric.closedBall (0 : ℝ × ℝ) R) < ⊤ := measure_closedBall_lt_top
  have h := norm_setIntegral_le_of_norm_le_const hfin
    (f := fun u => ‖iteratedFDeriv ℝ p m u‖) (C := S) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hS u)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)

/-! ### Leibniz bounds -/

/-- Leibniz bound for a product, uniformly in the order up to `p` (PROVEN). -/
theorem iteratedFDeriv_mul_bound {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {p : ℕ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i (fun y => f y * g y) u‖ ≤ 2 ^ p * (A * B) := by
  intro i hi u
  refine (norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top)).trans ?_
  have hsum : ∑ j ∈ Finset.range (i + 1), ((i.choose j : ℕ) : ℝ) = 2 ^ i := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f u‖ *
        ‖iteratedFDeriv ℝ (i - j) g u‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * A * B := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        gcongr
        · exact hA j (hj'.trans hi) u
        · exact hB (i - j) ((Nat.sub_le i j).trans hi) u
    _ = 2 ^ i * (A * B) := by rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]; ring
    _ ≤ 2 ^ p * (A * B) := by
        gcongr
        norm_num

/-- Derivatives of powers grow at most geometrically (PROVEN). -/
theorem iteratedFDeriv_pow_bound {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {p : ℕ} {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ B) (n : ℕ) :
    ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i (fun y => g y ^ n) u‖ ≤ (2 ^ p * B) ^ n := by
  induction n with
  | zero =>
    intro i hi u
    simp only [pow_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne hpos.ne']; simp
  | succ n ih =>
    intro i hi u
    have h := iteratedFDeriv_mul_bound hg (hg.pow n) (by linarith) (by positivity) hB ih i hi u
    have hfun : (fun y => g y ^ (n + 1)) = fun y => g y * g y ^ n := by
      funext y; ring
    rw [hfun]
    refine h.trans (le_of_eq ?_)
    ring

/-! ### The planar transform under dilations -/

/-- **Dilation of a planar propagator** (PROVEN): for `a > 0`,
`(a · m(a ·))^∨(y) = a⁻¹ m^∨(a⁻¹ y)` in two dimensions. -/
theorem shellInverseFourierInterpolation_scale (m : ℝ × ℝ → ℂ) {a : ℝ} (ha : 0 < a)
    (y : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun q => (a : ℂ) * m (a • q)) y =
      ((a⁻¹ : ℝ) : ℂ) * shellInverseFourierInterpolation m (a⁻¹ • y) := by
  unfold shellInverseFourierInterpolation
  set F : ℝ × ℝ → ℂ := fun u => (a : ℂ) *
    (m u * Complex.exp (Complex.I * ((momentumPairing u (a⁻¹ • y) : ℝ) : ℂ))) with hF
  have h1 : (fun q : ℝ × ℝ => (a : ℂ) * m (a • q) *
      Complex.exp (Complex.I * ((momentumPairing q y : ℝ) : ℂ))) = fun q => F (a • q) := by
    funext q
    have hp : momentumPairing (a • q) (a⁻¹ • y) = momentumPairing q y := by
      simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
    simp only [hF, hp]
    ring
  rw [h1, MeasureTheory.Measure.integral_comp_smul, hF, integral_const_mul]
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hfr, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Dilations of the cutoffs -/

theorem planeNorm_smul (a : ℝ) (q : ℝ × ℝ) : planeNorm (a • q) = |a| * planeNorm q := by
  unfold planeNorm
  have h : (a • q).1 ^ 2 + (a • q).2 ^ 2 = a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem norm_le_planeNorm (q : ℝ × ℝ) : ‖q‖ ≤ planeNorm q := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_fst_le_planeNorm q) (abs_snd_le_planeNorm q)

theorem irCutoff_add (j k : ℕ) (q : ℝ × ℝ) :
    P.irCutoff c0 (j + k) q = P.irCutoff c0 j ((2 : ℝ) ^ k • q) := by
  unfold irCutoff
  rw [planeNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), pow_add, mul_assoc]

theorem irCutoff_scale (k : ℕ) (q : ℝ × ℝ) :
    P.irCutoff c0 k q = P.irCutoff c0 0 ((2 : ℝ) ^ k • q) := by
  rw [← P.irCutoff_add c0 0 k, zero_add]

theorem irShell_scale (k : ℕ) (q : ℝ × ℝ) :
    P.irShell c0 k q = P.irShell c0 0 ((2 : ℝ) ^ k • q) := by
  unfold irShell
  rw [← P.irCutoff_add c0 0 k, ← P.irCutoff_add c0 1 k, zero_add, add_comm 1 k]

theorem dispersion_chart_smul (w : ℤˣ) (a : ℝ) (q : ℝ × ℝ) :
    P.dispersion w (P.chart (a • q)) = (a : ℂ) * P.dispersion w (P.chart q) := by
  rw [dispersion_chart, dispersion_chart]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-! ### The power multipliers -/

/-- The power multiplier `f_k(q) χ̄_k(q)ⁿ / D̄_ω(Mq)`: the coefficient of `(-z)ⁿ` in the absorbed
single-scale multiplier divided by `1 + z`. -/
noncomputable def powerMultiplier (k n : ℕ) (w : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  (P.irShell c0 k q : ℂ) * (P.irCutoff c0 k q : ℂ) ^ n / P.dispersion w (P.chart q)

/-- **Scaling of the power multipliers** (PROVEN): `m_{k,n}(q) = 2^k m_{0,n}(2^k q)`. -/
theorem powerMultiplier_scale (k n : ℕ) (w : ℤˣ) (q : ℝ × ℝ) :
    P.powerMultiplier c0 k n w q =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * P.powerMultiplier c0 0 n w ((2 : ℝ) ^ k • q) := by
  unfold powerMultiplier
  rw [P.irShell_scale c0 k q, P.irCutoff_scale c0 k q, P.dispersion_chart_smul w]
  have h : (((2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_assoc', mul_div_mul_left _ _ h]

theorem powerMultiplier_eq_mul (k n : ℕ) (w : ℤˣ) :
    P.powerMultiplier c0 k n w =
      fun q => P.shellMultiplier c0 k 0 w q * ((P.irCutoff c0 k q : ℂ)) ^ n := by
  funext q
  simp only [powerMultiplier, shellMultiplier, absorbedShell, zero_mul, add_zero, div_one,
    mul_one]
  ring

/-- **Geometric expansion of the absorbed multiplier** (PROVEN): for `‖z‖ < 1`,
`f_k(1+z)/((1+zχ̄_k) D̄) = Σ_n (1+z)(-z)ⁿ m_{k,n}`. -/
theorem hasSum_shellMultiplier (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) (q : ℝ × ℝ) :
    HasSum (fun n => (1 + z) * ((-z) ^ n * P.powerMultiplier c0 k n w q))
      (P.shellMultiplier c0 k z w q) := by
  set χ : ℂ := (P.irCutoff c0 k q : ℂ) with hχdef
  have hχ : ‖χ‖ ≤ 1 := by
    have hm := P.irCutoff_mem c0 k q
    rw [hχdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2
  have hξ : ‖-z * χ‖ < 1 := by
    rw [norm_mul, norm_neg]
    calc ‖z‖ * ‖χ‖ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  have hg := (hasSum_geometric_of_norm_lt_one hξ).mul_left
    ((P.irShell c0 k q : ℂ) * (1 + z) / P.dispersion w (P.chart q))
  convert hg using 1
  · funext n
    simp only [powerMultiplier, ← hχdef]
    rw [mul_pow]
    ring
  · simp only [shellMultiplier, absorbedShell, ← hχdef]
    rw [show (1 : ℂ) - -z * χ = 1 + z * χ by ring]
    ring

/-- The torus propagator of the power multiplier `m_{k,n}`. -/
noncomputable def powerPropagator (L : ℝ) (k n : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ m ∈ irModes c0 L, P.powerMultiplier c0 k n w (adaptedMode L m) *
    Complex.exp (Complex.I * (RG.momentumPairing (adaptedMode L m) x : ℂ))

/-- **Geometric expansion of the single-scale propagator** (PROVEN). -/
theorem hasSum_positionPropagator (L : ℝ) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ)
    (x : ℝ × ℝ) :
    HasSum (fun n => (1 + z) * ((-z) ^ n * P.powerPropagator c0 L k n w x))
      (P.positionPropagator c0 L k z w x) := by
  have h := hasSum_sum (s := irModes c0 L) (fun m _ =>
    (P.hasSum_shellMultiplier c0 k hz w (adaptedMode L m)).mul_right
      (Complex.exp (Complex.I * (RG.momentumPairing (adaptedMode L m) x : ℂ))))
  have h2 := h.mul_left ((((L ^ 2)⁻¹ : ℝ) : ℂ))
  convert h2 using 1
  · funext n
    simp only [powerPropagator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · simp only [positionPropagator]

/-! ### Smoothness, support and derivative bounds -/

theorem contDiff_irCutoff (hc : 0 < c0) (k : ℕ) : ContDiff ℝ ∞ (fun q => P.irCutoff c0 k q) := by
  rw [contDiff_iff_contDiffAt]
  intro q₀
  by_cases hq : q₀ = 0
  · subst hq
    have hev : (fun q => P.irCutoff c0 k q) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {q : ℝ × ℝ | planeNorm q < c0 / 2 ^ (k + 1)} :=
        isOpen_lt continuous_planeNorm continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | planeNorm q < c0 / 2 ^ (k + 1)} := by
        simp only [Set.mem_ofPred_eq, planeNorm, Prod.fst_zero, Prod.snd_zero]
        norm_num
        positivity
      filter_upwards [hopen.mem_nhds hmem] with q hq'
      unfold irCutoff irProfile
      apply P.chi.eq_one
      have hq0 := planeNorm_nonneg q
      have hpow : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rw [lt_div_iff₀ hpow, pow_succ] at hq'
      rw [div_le_one hc]
      nlinarith
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact P.contDiffAt_irCutoff c0 k hq

theorem contDiff_irCutoff_complex (hc : 0 < c0) (k : ℕ) :
    ContDiff ℝ ∞ (fun q => (P.irCutoff c0 k q : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (P.contDiff_irCutoff c0 hc k)

theorem contDiff_powerMultiplier (hc : 0 < c0) (k n : ℕ) (w : ℤˣ) :
    ContDiff ℝ ∞ (P.powerMultiplier c0 k n w) := by
  rw [P.powerMultiplier_eq_mul c0 k n w]
  exact (P.contDiff_shellMultiplier c0 hc k (by simp) w).mul
    ((P.contDiff_irCutoff_complex c0 hc k).pow n)

theorem powerMultiplier_eq_zero_of_le (hc : 0 < c0) (k n : ℕ) (w : ℤˣ) {q : ℝ × ℝ}
    (hq : c0 ≤ 2 ^ k * planeNorm q) : P.powerMultiplier c0 k n w q = 0 := by
  have h : P.irShell c0 k q = 0 := by
    rw [P.irShell_scale c0 k q]
    apply P.irShell_zero_eq_zero_of_le c0 hc
    rw [planeNorm_smul, abs_of_pos (by positivity)]
    exact hq
  simp [powerMultiplier, h]

theorem powerMultiplier_eq_zero_of_norm (hc : 0 < c0) (k n : ℕ) (w : ℤˣ) {q : ℝ × ℝ}
    (hq : c0 < ‖q‖) : P.powerMultiplier c0 k n w q = 0 := by
  apply P.powerMultiplier_eq_zero_of_le c0 hc k n w
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 := norm_le_planeNorm q
  have h3 := planeNorm_nonneg q
  nlinarith

theorem hasCompactSupport_powerMultiplier (hc : 0 < c0) (k n : ℕ) (w : ℤˣ) :
    HasCompactSupport (P.powerMultiplier c0 k n w) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hq (P.powerMultiplier_eq_zero_of_norm c0 hc k n w (lt_of_not_ge hlt))

theorem hasCompactSupport_irCutoff_complex (hc : 0 < c0) :
    HasCompactSupport (fun q => (P.irCutoff c0 0 q : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  apply hq
  have hpn : c0 ≤ planeNorm q := (lt_of_not_ge hlt).le.trans (norm_le_planeNorm q)
  have h0 : P.irCutoff c0 0 q = 0 := by
    unfold irCutoff irProfile
    apply P.chi.eq_zero
    rw [pow_zero, one_mul, le_div_iff₀ hc]
    linarith
  simp [h0]

/-- **Derivative bounds of the power multipliers, geometric in the power** (PROVEN). -/
theorem exists_powerMultiplier_bound (hc : 0 < c0) (p : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ ∀ (n : ℕ) (w : ℤˣ), ∀ i ≤ p, ∀ u,
      ‖iteratedFDeriv ℝ i (P.powerMultiplier c0 0 n w) u‖ ≤ A * B ^ n := by
  obtain ⟨A₁, hA₁, h₁⟩ := (P.hasCompactSupport_shellMultiplier_zero c0 hc 1).exists_bound_iteratedFDeriv
    (P.contDiff_shellMultiplier_zero c0 hc 1) p
  obtain ⟨A₂, hA₂, h₂⟩ :=
    (P.hasCompactSupport_shellMultiplier_zero c0 hc (-1)).exists_bound_iteratedFDeriv
      (P.contDiff_shellMultiplier_zero c0 hc (-1)) p
  obtain ⟨B₀, hB₀, hB⟩ := (P.hasCompactSupport_irCutoff_complex c0 hc).exists_bound_iteratedFDeriv
    (P.contDiff_irCutoff_complex c0 hc 0) p
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ max 1 B₀ := le_max_left _ _
  refine ⟨2 ^ p * (A₁ + A₂), 2 ^ p * max 1 B₀, by positivity, by nlinarith,
    fun n w i hi u => ?_⟩
  rw [P.powerMultiplier_eq_mul c0 0 n w]
  have hpow := iteratedFDeriv_pow_bound (P.contDiff_irCutoff_complex c0 hc 0) hB1
    (fun i hi u => (hB i hi u).trans (le_max_right _ _)) n
  have hm : ∀ i ≤ p, ∀ u, ‖iteratedFDeriv ℝ i (P.shellMultiplier c0 0 0 w) u‖ ≤ A₁ + A₂ := by
    rcases Int.units_eq_one_or w with rfl | rfl
    · intro i hi u; exact (h₁ i hi u).trans (le_add_of_nonneg_right hA₂)
    · intro i hi u; exact (h₂ i hi u).trans (le_add_of_nonneg_left hA₁)
  have := iteratedFDeriv_mul_bound (P.contDiff_shellMultiplier_zero c0 hc w)
    ((P.contDiff_irCutoff_complex c0 hc 0).pow n) (by positivity) (by positivity) hm hpow i hi u
  refine this.trans (le_of_eq ?_)
  ring

/-- **Planar decay of the power multipliers, geometric in the power** (PROVEN). -/
theorem planarPower_decay (hc : 0 < c0) (q : ℕ) :
    ∃ K B : ℝ, 0 ≤ K ∧ 1 ≤ B ∧ ∀ (n : ℕ) (w : ℤˣ) (y : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) y‖ *
        ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q) ≤ K * B ^ n := by
  obtain ⟨A, B, hA, hB, hbd⟩ := P.exists_powerMultiplier_bound c0 hc (2 * q)
  set V := volume.real (Metric.closedBall (0 : ℝ × ℝ) c0) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set c := ((2 * Real.pi) ^ 2)⁻¹ * (4 ^ q * (1 + 2 * (4 * Real.pi) ^ (2 * q))) with hc'
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * ((2 * q + 1) * (A * V)), B, by positivity, hB, fun n w y => ?_⟩
  refine (planar_decay_pow_le (P.contDiff_powerMultiplier c0 hc 0 n w)
    (P.hasCompactSupport_powerMultiplier c0 hc 0 n w) q y).trans ?_
  have hint : ∀ p ∈ Finset.range (2 * q + 1),
      ∫ u, ‖iteratedFDeriv ℝ p (P.powerMultiplier c0 0 n w) u‖ ≤ A * B ^ n * V := by
    intro p hp
    exact integral_norm_iteratedFDeriv_le
      (fun u hu => P.powerMultiplier_eq_zero_of_norm c0 hc 0 n w hu) p
      (hbd n w p (by have := Finset.mem_range.mp hp; omega))
  have hsum := Finset.sum_le_sum hint
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc c * ∑ p ∈ Finset.range (2 * q + 1), ∫ u, ‖iteratedFDeriv ℝ p (P.powerMultiplier c0 0 n w) u‖
      ≤ c * (((2 * q + 1 : ℕ) : ℝ) * (A * B ^ n * V)) := by gcongr
    _ = c * ((2 * q + 1) * (A * V)) * B ^ n := by push_cast; ring

/-- **Planar propagator of `m_{k,n}` by dilation** (PROVEN). -/
theorem planarPower_scale (k n : ℕ) (w : ℤˣ) (y : ℝ × ℝ) :
    shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) y =
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) (((2 : ℝ) ^ k)⁻¹ • y) := by
  have h : P.powerMultiplier c0 k n w = fun q =>
      (((2 : ℝ) ^ k : ℝ) : ℂ) * P.powerMultiplier c0 0 n w ((2 : ℝ) ^ k • q) :=
    funext (P.powerMultiplier_scale c0 k n w)
  rw [h, shellInverseFourierInterpolation_scale _ (by positivity)]

end GMT20Parameters

end TiltedIsing.Impl.Reference
