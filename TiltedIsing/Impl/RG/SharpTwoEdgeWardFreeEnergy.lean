-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardZeroFree
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # The zero-free disc from the free-energy series

GMT20 §4 ("from the construction of the correlation functions of the model, see
e.g. [BFM09, Sections 3 and 4]"); manuscript §5.7.3 [`sec:height-gaussianity`] (`external-GMT17-sec632`,
`external-GMT17-cor1`). The vacuum part of the multiscale construction of the reference model
bounds the Taylor coefficients of the free energy `log W_{L,N}(g)` (the sum of the vacuum trees),
`|[gⁿ] log W_{L,N}| ≤ C L² ε₀⁻ⁿ`, with `ε₀` independent of `L` and `N`. This file proves, with
no further input, that such a bound gives the zero-free disc `GMT20WardZeroFreeRadius` of
`SharpTwoEdgeWardZeroFree`:

* `PowerSeriesEval.derivative_logOf_mul`: for `f(0) = 1`, the formal identity
  `(log f)' · f = f'` (Mathlib's `PowerSeries.logOf f = log(1 + X) ∘ (f - 1)`);
* `PowerSeriesEval.hasDerivAt_tsum_coeff`: a power series converging absolutely at `r'` is
  differentiable on `|z| < r < r'`, with the termwise derivative;
* `PowerSeriesEval.polynomial_ne_zero_of_logOf_absConv`: a polynomial `f` with `f(0) = 1`
  whose formal logarithm converges absolutely on `|g| < ε` has no zero there. Proof:
  `H = f · exp(-log f)` has derivative `(f' - f (log f)') exp(-log f) = 0` on the disc, so
  `H ≡ H(0) = 1`;
* `gmt20WardZeroFreeRadius_of_freeEnergyBound`: the named vacuum bound
  `GMT20WardFreeEnergyBound P ε₀ C` (NOT proved; the vacuum part of the infrared theorem)
  gives `GMT20WardZeroFreeRadius P ε₀`.
-/

@[expose] public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

namespace PowerSeriesEval

/-! ### The formal identity `(log f)' f = f'` -/

/-- For `f(0) = 1`: `(log f)' · f = f'`. -/
theorem derivative_logOf_mul (f : PowerSeries ℂ) (h0 : constantCoeff f = 1) :
    d⁄dX (logOf f) * f = d⁄dX f := by
  have hs : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, h0, map_one, sub_self])
  have hlog := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := ℂ))
  rw [map_mul, map_one, map_add, map_one, coe_substAlgHom, subst_X hs, add_sub_cancel] at hlog
  rw [logOf_eq, derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero,
    mul_right_comm, hlog, one_mul]

/-! ### Termwise differentiation inside the disc of absolute convergence -/

/-- Inside the disc of absolute convergence the derivative series converges absolutely. -/
theorem absConv_derivative_of_lt (p : PowerSeries ℂ) {r r' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hp : AbsConv p r') :
    Summable fun n => ‖coeff n p‖ * (n * r ^ (n - 1)) := by
  have hr' : 0 < r' := hr.trans hrr
  have hp' : Summable fun n => ‖coeff n p‖ * r' ^ n := by
    refine hp.congr fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
  set S := ∑' n, ‖coeff n p‖ * r' ^ n
  have hb (n : ℕ) : ‖coeff n p‖ * r' ^ n ≤ S :=
    hp'.le_tsum n fun _ _ => by positivity
  have hq : ‖r / r'‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hr hr'), div_lt_one hr']
    exact hrr
  have hgeo : Summable fun n : ℕ => (n : ℝ) * (r / r') ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hq |>.congr fun n => by simp
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hgeo.mul_left (S / r)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : r ^ (n - 1) = r ^ n / r := by
    rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, div_pow]
  have hr'n : 0 < r' ^ n := pow_pos hr' n
  calc ‖coeff n p‖ * (n * (r ^ n / r)) = (‖coeff n p‖ * r' ^ n) * (n * (r ^ n / r' ^ n)) / r := by
        field_simp
    _ ≤ S * (n * (r ^ n / r' ^ n)) / r := by
        gcongr
        exact hb n
    _ = S / r * (n * (r ^ n / r' ^ n)) := by ring

/-- **Termwise derivative.** If `Σ ‖pₙ‖ r'ⁿ < ∞` and `‖z‖ < r < r'`, then
`w ↦ Σ' pₙ wⁿ` has derivative `Σ' [wⁿ] p' · zⁿ` at `z`, and the derivative series converges
absolutely at `z`. -/
theorem hasDerivAt_tsum_coeff (p : PowerSeries ℂ) {r r' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hp : AbsConv p r') {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (fun w => ∑' n, coeff n p * w ^ n) (∑' n, coeff n (d⁄dX p) * z ^ n) z ∧
      AbsConv (d⁄dX p) z := by
  have hu := absConv_derivative_of_lt p hr hrr hp
  have hball : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hg (n : ℕ) (y : ℂ) : HasDerivAt (fun w => coeff n p * w ^ n)
      (coeff n p * ((n : ℂ) * y ^ (n - 1))) y :=
    (hasDerivAt_pow n y).const_mul _
  have hg' (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) r) :
      ‖coeff n p * ((n : ℂ) * y ^ (n - 1))‖ ≤ ‖coeff n p‖ * (n * r ^ (n - 1)) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hy' : ‖y‖ ≤ r := le_of_lt (by simpa using hy)
    gcongr
  have hz' : z ∈ Metric.ball (0 : ℂ) r := by simpa using hz
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hD := hasDerivAt_tsum_of_isPreconnected hu hball (convex_ball _ _).isPreconnected
    (fun n y _ => hg n y) hg' h0 (by
      refine (summable_of_ne_finset_zero (s := {0}) fun n hn => ?_)
      simp only [Finset.mem_singleton] at hn
      simp [zero_pow hn]) hz'
  have hshift : ∑' n, coeff n p * ((n : ℂ) * z ^ (n - 1)) =
      ∑' n, coeff n (d⁄dX p) * z ^ n := by
    have hsum : Summable fun n => coeff n p * ((n : ℂ) * z ^ (n - 1)) :=
      Summable.of_norm_bounded hu fun n => hg' n z hz'
    rw [hsum.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, coeff_derivative]
    refine tsum_congr fun n => ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  refine ⟨hshift ▸ hD, ?_⟩
  unfold AbsConv
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr hu)
  rw [coeff_derivative, norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one]
  have hz'' : ‖z‖ ≤ r := hz.le
  calc ‖coeff (n + 1) p‖ * ‖(n : ℂ) + 1‖ * ‖z‖ ^ n
      ≤ ‖coeff (n + 1) p‖ * ((n : ℝ) + 1) * r ^ n := by
        gcongr
        exact le_of_eq (by norm_cast)
    _ = ‖coeff (n + 1) p‖ * (((n : ℝ) + 1) * r ^ n) := by ring

/-! ### The zero-free disc from the logarithm -/

/-- **A polynomial with absolutely convergent logarithm has no zero.** Let `f` be a power
series with `f(0) = 1` and `[gⁿ] f = 0` for `n ≥ M`. If the formal logarithm `log f`
converges absolutely at every `‖g‖ < ε`, then `Σ_{n < M} [gⁿ] f · gⁿ ≠ 0` for `‖g‖ < ε`. -/
theorem polynomial_ne_zero_of_logOf_absConv (f : PowerSeries ℂ) (h0 : constantCoeff f = 1)
    (M : ℕ) (hf : ∀ n, M ≤ n → coeff n f = 0) (ε : ℝ)
    (hlog : ∀ g : ℂ, ‖g‖ < ε → AbsConv (logOf f) g) (g : ℂ) (hg : ‖g‖ < ε) :
    ∑ n ∈ Finset.range M, coeff n f * g ^ n ≠ 0 := by
  obtain ⟨r, hgr, hrε⟩ := exists_between hg
  obtain ⟨r', hrr', hr'ε⟩ := exists_between hrε
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg g) hgr
  have hr'0 : 0 < r' := hr.trans hrr'
  have hℓ : AbsConv (logOf f) (r' : ℂ) := hlog _ (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0]; exact hr'ε)
  have hfr : AbsConv f (r' : ℂ) := absConv_of_coeff_eq_zero _ M hf
  set U := Metric.ball (0 : ℂ) r
  set F : ℂ → ℂ := fun w => ∑' n, coeff n f * w ^ n
  set G : ℂ → ℂ := fun w => ∑' n, coeff n (logOf f) * w ^ n
  have hFeq (w : ℂ) : F w = ∑ n ∈ Finset.range M, coeff n f * w ^ n :=
    tsum_eq_sum fun n hn => by rw [hf n (by simpa using hn), zero_mul]
  have hder (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (fun w => F w * Complex.exp (-G w)) 0 w := by
    have hw' : ‖w‖ < r := by simpa [U] using hw
    obtain ⟨hFd, hFa⟩ := hasDerivAt_tsum_coeff f hr hrr' hfr hw'
    obtain ⟨hGd, hGa⟩ := hasDerivAt_tsum_coeff (logOf f) hr hrr' hℓ hw'
    have hfw : AbsConv f w := absConv_of_coeff_eq_zero _ M hf
    have hprod := (hasSum_mul hGa hfw hGa.of_norm.hasSum hfw.of_norm.hasSum).2
    rw [derivative_logOf_mul f h0] at hprod
    have hkey : (∑' n, coeff n (d⁄dX (logOf f)) * w ^ n) * F w =
        ∑' n, coeff n (d⁄dX f) * w ^ n := hprod.tsum_eq.symm
    have := hFd.mul (hGd.neg.cexp)
    convert this using 1
    rw [← hkey]
    ring
  have hdiff : DifferentiableOn ℂ (fun w => F w * Complex.exp (-G w)) U :=
    fun w hw => (hder w hw).differentiableAt.differentiableWithinAt
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    hdiff (fun w hw => (hder w hw).deriv) (Metric.mem_ball_self hr)
    (show g ∈ U by simpa [U] using hgr)
  have hF0 : F 0 = 1 := by
    rw [hFeq]
    rw [Finset.sum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff_apply, h0]
    · intro n _ hn; simp [zero_pow hn]
    · intro h0M
      have : coeff 0 f = 0 := hf 0 (by simpa using h0M)
      rw [coeff_zero_eq_constantCoeff_apply, h0] at this
      exact absurd this one_ne_zero
  have hG0 : G 0 = 0 := by
    simp only [G]
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf h0]
    · intro n hn; simp [zero_pow hn]
  rw [hF0, hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  intro hzero
  rw [← hFeq] at hzero
  rw [hzero, zero_mul] at hconst
  exact one_ne_zero hconst

end PowerSeriesEval

/-! ### The vacuum bound of the infrared construction and the zero-free disc -/

/-- **Named analytic input (NOT proved): the vacuum bound of the multiscale construction,
uniform in the cutoff and in the volume.** There are `ε₀ > 0` and `C` such that for every
`L ≥ 1`, every `N` and every `n`, the `n`-th Taylor coefficient of the free energy
`log W_{L,N}` (Mathlib's formal `logOf` of the Ward partition series) is at most
`C L² ε₀⁻ⁿ`. This is the form in which the tree expansion of the vacuum diagrams gives it
(GMT17 §6.3.2, Cor. 1; BFM09 §§3–4), with the radius `ε₀` controlled by the running coupling
flow of the reference model (an external input and the infrared comparison). -/
def GMT20WardFreeEnergyBound (P : GMT20WardTorusParameters) (ε₀ C : ℝ) : Prop :=
  ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (N n : ℕ),
    ‖coeff n (logOf (gmt20WardPartitionSeries P L hL N))‖ ≤ C * L ^ 2 * (ε₀⁻¹) ^ n

/-- **The zero-free disc from the vacuum bound** (PROVED; conditional helper). -/
theorem gmt20WardZeroFreeRadius_of_freeEnergyBound (P : GMT20WardTorusParameters) {ε₀ C : ℝ}
    (hε₀ : 0 < ε₀) (h : GMT20WardFreeEnergyBound P ε₀ C) : GMT20WardZeroFreeRadius P ε₀ := by
  intro L hL hL₁ N g hg
  have hlog (g' : ℂ) (hg' : ‖g'‖ < ε₀) :
      PowerSeriesEval.AbsConv (logOf (gmt20WardPartitionSeries P L hL N)) g' := by
    have hq : ‖g'‖ / ε₀ < 1 := (div_lt_one hε₀).mpr hg'
    have hgeo : Summable fun n : ℕ => C * L ^ 2 * (‖g'‖ / ε₀) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hq).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeo
    rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv _ (ε₀ ^ n), ← inv_pow]
    calc ‖coeff n (logOf (gmt20WardPartitionSeries P L hL N))‖ * ‖g'‖ ^ n
        ≤ C * L ^ 2 * (ε₀⁻¹) ^ n * ‖g'‖ ^ n := by gcongr; exact h L hL hL₁ N n
      _ = C * L ^ 2 * (‖g'‖ ^ n * (ε₀⁻¹) ^ n) := by ring
  have hne := PowerSeriesEval.polynomial_ne_zero_of_logOf_absConv _
    (gmt20WardPartitionSeries_constantCoeff P L hL N) (gmt20WardExpDegree L hL N)
    (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1 ε₀ hlog g hg
  rwa [tsum_eq_sum (s := Finset.range (gmt20WardExpDegree L hL N)) fun n hn => by
    have h0 := (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1 n (by simpa using hn)
    change coeff n (gmt20WardTwoSourceSeries P L hL N (fun _ => ∅) ∅) * g ^ n = 0
    rw [h0, zero_mul]]

end TiltedIsing.Impl.RG

/-!
## Statements

### `PowerSeriesEval.polynomial_ne_zero_of_logOf_absConv` (PROVED, unconditional)

* Lean: `∀ f, constantCoeff f = 1 → ∀ M, (∀ n ≥ M, [gⁿ] f = 0) → ∀ ε,
  (∀ g, ‖g‖ < ε → AbsConv (logOf f) g) → ∀ g, ‖g‖ < ε → Σ_{n<M} [gⁿ] f gⁿ ≠ 0`.
* Proof: `(log f)' f = f'` formally (`derivative_logOf_mul`, from Mathlib's
  `derivative_log_mul_one_add_X` and `derivative_subst`); the series of `log f` and of its
  derivative converge absolutely on `|z| < r < r' < ε` (`hasDerivAt_tsum_coeff`, by
  `hasDerivAt_tsum_of_isPreconnected`); the Cauchy product gives `G'(z) F(z) = F'(z)`; so
  `F e^{-G}` has zero derivative on the ball, equals its value `1` at `0`, and `F ≠ 0`.

### `GMT20WardFreeEnergyBound P ε₀ C` (named analytic input; NOT proved)

* `∀ L (hL : 0 < L), 1 ≤ L → ∀ N n, ‖[gⁿ] log W_{L,N}‖ ≤ C L² ε₀⁻ⁿ`.
* Source: the vacuum part of the reference construction (GMT20 §4 → BFM09 §§3–4;
  manuscript §5.7.3 [`sec:height-gaussianity`] → GMT17 §6.3.2, Cor. 1).

### `gmt20WardZeroFreeRadius_of_freeEnergyBound` (conditional helper)

* `0 < ε₀ → GMT20WardFreeEnergyBound P ε₀ C → GMT20WardZeroFreeRadius P ε₀`.
-/
