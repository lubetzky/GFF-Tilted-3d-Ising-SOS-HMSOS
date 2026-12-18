-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # The one-dimensional periodized Gaussian and its derivatives

The reference potential is a normalized radial Gaussian (§5.7.1 [`sec:sharp-source-flow`]), whose
width the paper fixes only up to a compact range of dilations. This file uses the width of
`v₀(y) = π⁻¹ e^{-|y|²}`, a choice of the Lean development. Its periodization on the square
torus of side `L` factors as `π⁻¹ θ_L(y₁) θ_L(y₂)` with
`θ_L(u) = Σ_{a ∈ ℤ} e^{-(u + L a)²}`. This file proves, uniformly in `L ≥ 1`:
`θ_L` is `C²` with termwise derivatives, and `θ_L`, `θ_L'`, `θ_L''` are
bounded by `M e^{-‖u‖²/4}`, where `‖u‖` is the distance to `L ℤ`.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- `e^{-x²}`. -/
@[expose] noncomputable def referenceUV_gauss0 (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- `(e^{-x²})' = -2x e^{-x²}`. -/
@[expose] noncomputable def referenceUV_gauss1 (x : ℝ) : ℝ := -2 * x * Real.exp (-x ^ 2)

/-- `(e^{-x²})'' = (4x² - 2) e^{-x²}`. -/
@[expose] noncomputable def referenceUV_gauss2 (x : ℝ) : ℝ := (4 * x ^ 2 - 2) * Real.exp (-x ^ 2)

theorem referenceUV_gauss0_hasDerivAt (x : ℝ) :
    HasDerivAt referenceUV_gauss0 (referenceUV_gauss1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -1 * y ^ 2) (-1 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-1)
  have h := h1.exp
  unfold referenceUV_gauss0 referenceUV_gauss1
  convert h using 1
  · funext y; ring_nf
  · push_cast; ring_nf

theorem referenceUV_gauss1_hasDerivAt (x : ℝ) :
    HasDerivAt referenceUV_gauss1 (referenceUV_gauss2 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -1 * y ^ 2) (-1 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-1)
  have h := ((hasDerivAt_id' x).const_mul (-2 : ℝ)).mul h1.exp
  unfold referenceUV_gauss1 referenceUV_gauss2
  convert h using 1
  · funext y; simp only [Pi.mul_apply]; ring_nf
  · push_cast; ring_nf

theorem referenceUV_gauss2_continuous : Continuous referenceUV_gauss2 := by
  unfold referenceUV_gauss2; fun_prop

private theorem abs_le_exp_half_sq (x : ℝ) : |x| ≤ Real.exp (x ^ 2 / 2) := by
  have h := Real.add_one_le_exp (x ^ 2 / 2)
  nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1)]

private theorem sq_le_exp_half_sq (x : ℝ) : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
  have h := Real.add_one_le_exp (x ^ 2 / 2)
  nlinarith [sq_nonneg x]

/-- A common Gaussian bound for the three jets. -/
theorem referenceUV_gaussJet_le (x : ℝ) :
    |referenceUV_gauss0 x| ≤ 10 * Real.exp (-x ^ 2 / 2) ∧
      |referenceUV_gauss1 x| ≤ 10 * Real.exp (-x ^ 2 / 2) ∧
      |referenceUV_gauss2 x| ≤ 10 * Real.exp (-x ^ 2 / 2) := by
  have e := Real.exp_pos (-x ^ 2 / 2)
  have ee : Real.exp (-x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring]
  have h1 := abs_le_exp_half_sq x
  have h2 := sq_le_exp_half_sq x
  have hle : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  refine ⟨?_, ?_, ?_⟩
  · unfold referenceUV_gauss0
    rw [abs_of_pos (Real.exp_pos _), ee]
    nlinarith
  · unfold referenceUV_gauss1
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ee]
    have : |(-2 : ℝ)| = 2 := by norm_num
    rw [this]
    have key : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
      calc |x| * Real.exp (-x ^ 2 / 2) ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h1 e.le
        _ = 1 := hinv
    nlinarith [abs_nonneg x]
  · unfold referenceUV_gauss2
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ee]
    have key : x ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 2 := by
      calc x ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h2 e.le
        _ = 2 := by rw [mul_assoc, hinv, mul_one]
    have habs : |4 * x ^ 2 - 2| ≤ 4 * x ^ 2 + 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    calc |4 * x ^ 2 - 2| * (Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2))
        ≤ (4 * x ^ 2 + 2) * (Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ = (4 * (x ^ 2 * Real.exp (-x ^ 2 / 2)) + 2 * Real.exp (-x ^ 2 / 2)) *
            Real.exp (-x ^ 2 / 2) := by ring
      _ ≤ (4 * 2 + 2 * 1) * Real.exp (-x ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ e.le; nlinarith
      _ = 10 * Real.exp (-x ^ 2 / 2) := by ring

/-- Gaussian decay over `ℤ`: `Σ_n e^{-c n²}` converges for `c > 0` (the same
argument as `Reference.summable_int_exp_neg_mul_sq`). -/
theorem referenceUV_summable_int_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hgeo : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeo
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- Shifted Gaussian factor: `e^{-(x+La)²/2} ≤ e^{x²/2} e^{-a²/4}` for `L ≥ 1`. -/
theorem referenceUV_exp_shift_le {L : ℝ} (hL : 1 ≤ L) (x : ℝ) (a : ℤ) :
    Real.exp (-(x + L * a) ^ 2 / 2) ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(1 / 4) * (a : ℝ) ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (a : ℝ) ^ 2 ≤ (L * a) ^ 2 := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg (a : ℝ))]
  nlinarith [sq_nonneg (2 * x + L * a)]

/-- The periodization `Σ_a g(u + L a)`. -/
@[expose] noncomputable def referenceUV_thetaSum (g : ℝ → ℝ) (L u : ℝ) : ℝ :=
  ∑' a : ℤ, g (u + L * a)

/-- Summability and a local bound for a Gaussian-dominated profile. -/
theorem referenceUV_thetaSum_summable {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ 10 * Real.exp (-x ^ 2 / 2))
    {L : ℝ} (hL : 1 ≤ L) (u : ℝ) : Summable fun a : ℤ => g (u + L * a) := by
  refine Summable.of_norm_bounded
    ((referenceUV_summable_int_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_left
      (10 * Real.exp (u ^ 2 / 2))) fun a => ?_
  rw [Real.norm_eq_abs]
  refine (hg _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (referenceUV_exp_shift_le hL u a) (by norm_num)

/-- Integer translations by `L` leave the periodization unchanged. -/
theorem referenceUV_thetaSum_add_int (g : ℝ → ℝ) (L u : ℝ) (k : ℤ) :
    referenceUV_thetaSum g L (u + L * k) = referenceUV_thetaSum g L u := by
  unfold referenceUV_thetaSum
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  apply tsum_congr
  intro a
  simp only [Equiv.coe_addRight, Int.cast_add]
  ring_nf

/-- The periodization is `L`-periodic. -/
theorem referenceUV_thetaSum_periodic (g : ℝ → ℝ) (L : ℝ) :
    Function.Periodic (referenceUV_thetaSum g L) L := fun u => by
  have h := referenceUV_thetaSum_add_int g L u 1
  rwa [Int.cast_one, mul_one] at h

/-- **Decay on the circle.** For `L ≥ 1` the periodization of a Gaussian-dominated
profile is at most `10 S e^{-‖u‖²/4}`, `‖u‖` the distance of `u` to `L ℤ` and
`S = Σ_a e^{-a²/16}`. -/
theorem referenceUV_thetaSum_le {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ 10 * Real.exp (-x ^ 2 / 2))
    {L : ℝ} (hL : 1 ≤ L) (u : ℝ) :
    |referenceUV_thetaSum g L u| ≤
      10 * (∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ) ^ 2)) *
        Real.exp (-‖(u : AddCircle L)‖ ^ 2 / 4) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨k, w, hwdef, hw, hw2⟩ : ∃ (k : ℤ) (w : ℝ), u = w + L * k ∧
      ‖(u : AddCircle L)‖ = |w| ∧ |w| ≤ L / 2 := by
    refine ⟨round (L⁻¹ * u), u - round (L⁻¹ * u) * L, by ring, by rw [AddCircle.norm_eq], ?_⟩
    have h := abs_sub_round (L⁻¹ * u)
    have e : u - round (L⁻¹ * u) * L = L * (L⁻¹ * u - round (L⁻¹ * u)) := by field_simp
    rw [e, abs_mul, abs_of_pos hL0]
    have := mul_le_mul_of_nonneg_left h hL0.le
    linarith
  have hθ : referenceUV_thetaSum g L u = referenceUV_thetaSum g L w := by
    rw [hwdef, referenceUV_thetaSum_add_int]
  have hS := referenceUV_summable_int_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)
  have hterm (a : ℤ) : |g (w + L * a)| ≤
      10 * Real.exp (-(1 / 16) * (a : ℝ) ^ 2) * Real.exp (-w ^ 2 / 4) := by
    refine (hg _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    rcases eq_or_ne a 0 with rfl | ha
    · simp; nlinarith [sq_nonneg w]
    · have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
      have hb : L * |(a : ℝ)| - L / 2 ≤ |w + L * a| := by
        have := abs_sub_abs_le_abs_sub (L * a) (-w)
        rw [abs_mul, abs_of_pos hL0, abs_neg, sub_neg_eq_add, add_comm] at this
        linarith
      have h1 : |w| ≤ |w + L * a| := by nlinarith
      have h2 : |(a : ℝ)| / 2 ≤ |w + L * a| := by nlinarith
      have e1 : w ^ 2 ≤ (w + L * a) ^ 2 := by
        rw [← sq_abs w, ← sq_abs (w + L * a)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have e2 : (a : ℝ) ^ 2 / 4 ≤ (w + L * a) ^ 2 := by
        rw [← sq_abs (a : ℝ), ← sq_abs (w + L * a)]
        nlinarith [abs_nonneg (a : ℝ)]
      nlinarith
  rw [hθ, hw]
  unfold referenceUV_thetaSum
  have hsum : Summable fun a : ℤ => 10 * Real.exp (-(1 / 16) * (a : ℝ) ^ 2) *
      Real.exp (-w ^ 2 / 4) := (hS.mul_left 10).mul_right _
  have H := tsum_of_norm_bounded hsum.hasSum (fun a => by rw [Real.norm_eq_abs]; exact hterm a)
  rw [Real.norm_eq_abs] at H
  refine H.trans_eq ?_
  rw [tsum_mul_right, tsum_mul_left, sq_abs]

/-- Termwise differentiation of the periodization. -/
theorem referenceUV_thetaSum_hasDerivAt {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hg : ∀ x, |g x| ≤ 10 * Real.exp (-x ^ 2 / 2))
    (hg' : ∀ x, |g' x| ≤ 10 * Real.exp (-x ^ 2 / 2)) {L : ℝ} (hL : 1 ≤ L) (u : ℝ) :
    HasDerivAt (referenceUV_thetaSum g L) (referenceUV_thetaSum g' L u) u := by
  let R := (|u| + 1) ^ 2
  let bnd : ℤ → ℝ := fun a => 10 * Real.exp (R / 2) * Real.exp (-(1 / 4) * (a : ℝ) ^ 2)
  have hb : Summable bnd :=
    (referenceUV_summable_int_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_left _
  have hball : ∀ y ∈ Metric.ball u 1, y ^ 2 ≤ R := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have : |y| ≤ |u| + 1 := by
      have := abs_sub_abs_le_abs_sub y u
      linarith
    simp only [R]
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have H := hasDerivAt_tsum_of_isPreconnected (g := fun (a : ℤ) (y : ℝ) => g (y + L * a))
    (g' := fun (a : ℤ) (y : ℝ) => g' (y + L * a)) hb Metric.isOpen_ball
    (convex_ball u 1).isPreconnected
    (fun a y _ => by
      have h2 := (hd (y + L * a)).comp y ((hasDerivAt_id' y).add_const (L * a))
      rw [mul_one] at h2
      exact h2)
    (fun a y hy => by
      rw [Real.norm_eq_abs]
      refine (hg' _).trans ?_
      simp only [bnd, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (referenceUV_exp_shift_le hL y a).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hball y hy]))
        (Real.exp_pos _).le)
    (Metric.mem_ball_self one_pos) (referenceUV_thetaSum_summable hg hL u)
    (Metric.mem_ball_self one_pos)
  exact H

/-- Continuity of the periodization of a continuous Gaussian-dominated profile. -/
theorem referenceUV_thetaSum_continuous {g : ℝ → ℝ} (hc : Continuous g)
    (hg : ∀ x, |g x| ≤ 10 * Real.exp (-x ^ 2 / 2)) {L : ℝ} (hL : 1 ≤ L) :
    Continuous (referenceUV_thetaSum g L) := by
  rw [continuous_iff_continuousAt]
  intro u
  let R := (|u| + 1) ^ 2
  have hball : ∀ y ∈ Metric.ball u 1, y ^ 2 ≤ R := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have : |y| ≤ |u| + 1 := by
      have := abs_sub_abs_le_abs_sub y u
      linarith
    simp only [R]
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have H := continuousOn_tsum (f := fun (a : ℤ) (y : ℝ) => g (y + L * a))
    (u := fun a : ℤ => 10 * Real.exp (R / 2) * Real.exp (-(1 / 4) * (a : ℝ) ^ 2))
    (s := Metric.ball u 1)
    (fun a => (hc.comp (continuous_id.add continuous_const)).continuousOn)
    ((referenceUV_summable_int_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_left _)
    (fun a y hy => by
      rw [Real.norm_eq_abs]
      refine (hg _).trans ?_
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (referenceUV_exp_shift_le hL y a).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hball y hy]))
        (Real.exp_pos _).le)
  exact H.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- The one-dimensional theta function `θ_L(u) = Σ_a e^{-(u+La)²}`. -/
@[expose] noncomputable def referenceUV_theta (L : ℝ) : ℝ → ℝ :=
  referenceUV_thetaSum referenceUV_gauss0 L

theorem referenceUV_theta_deriv {L : ℝ} (hL : 1 ≤ L) :
    deriv (referenceUV_theta L) = referenceUV_thetaSum referenceUV_gauss1 L := by
  funext u
  exact (referenceUV_thetaSum_hasDerivAt referenceUV_gauss0_hasDerivAt
    (fun x => (referenceUV_gaussJet_le x).1) (fun x => (referenceUV_gaussJet_le x).2.1) hL u).deriv

theorem referenceUV_theta_deriv2 {L : ℝ} (hL : 1 ≤ L) :
    deriv (deriv (referenceUV_theta L)) = referenceUV_thetaSum referenceUV_gauss2 L := by
  rw [referenceUV_theta_deriv hL]
  funext u
  exact (referenceUV_thetaSum_hasDerivAt referenceUV_gauss1_hasDerivAt
    (fun x => (referenceUV_gaussJet_le x).2.1) (fun x => (referenceUV_gaussJet_le x).2.2)
    hL u).deriv

/-- `θ_L` is `C²`. -/
theorem referenceUV_theta_contDiff {L : ℝ} (hL : 1 ≤ L) : ContDiff ℝ 2 (referenceUV_theta L) := by
  have hd0 : Differentiable ℝ (referenceUV_theta L) := fun u =>
    (referenceUV_thetaSum_hasDerivAt referenceUV_gauss0_hasDerivAt
      (fun x => (referenceUV_gaussJet_le x).1) (fun x => (referenceUV_gaussJet_le x).2.1)
      hL u).differentiableAt
  have hd1 : Differentiable ℝ (referenceUV_thetaSum referenceUV_gauss1 L) := fun u =>
    (referenceUV_thetaSum_hasDerivAt referenceUV_gauss1_hasDerivAt
      (fun x => (referenceUV_gaussJet_le x).2.1) (fun x => (referenceUV_gaussJet_le x).2.2)
      hL u).differentiableAt
  have hc2 : Continuous (referenceUV_thetaSum referenceUV_gauss2 L) :=
    referenceUV_thetaSum_continuous referenceUV_gauss2_continuous
      (fun x => (referenceUV_gaussJet_le x).2.2) hL
  have h1 : ContDiff ℝ 1 (referenceUV_thetaSum referenceUV_gauss1 L) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hd1, ?_⟩
    have : deriv (referenceUV_thetaSum referenceUV_gauss1 L) =
        referenceUV_thetaSum referenceUV_gauss2 L := by
      funext u
      exact (referenceUV_thetaSum_hasDerivAt referenceUV_gauss1_hasDerivAt
        (fun x => (referenceUV_gaussJet_le x).2.1) (fun x => (referenceUV_gaussJet_le x).2.2)
        hL u).deriv
    rw [this]; exact hc2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd0, by simp, by rw [referenceUV_theta_deriv hL]; exact h1⟩

/-- Decay of `θ_L`, `θ_L'`, `θ_L''` on the circle, uniformly in `L ≥ 1`. -/
theorem referenceUV_theta_jets_le {L : ℝ} (hL : 1 ≤ L) (u : ℝ) :
    let M := 10 * (∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ) ^ 2))
    let e := Real.exp (-‖(u : AddCircle L)‖ ^ 2 / 4)
    |referenceUV_theta L u| ≤ M * e ∧ |deriv (referenceUV_theta L) u| ≤ M * e ∧
      |deriv (deriv (referenceUV_theta L)) u| ≤ M * e := by
  intro M e
  rw [referenceUV_theta_deriv2 hL, referenceUV_theta_deriv hL]
  exact ⟨referenceUV_thetaSum_le (fun x => (referenceUV_gaussJet_le x).1) hL u,
    referenceUV_thetaSum_le (fun x => (referenceUV_gaussJet_le x).2.1) hL u,
    referenceUV_thetaSum_le (fun x => (referenceUV_gaussJet_le x).2.2) hL u⟩

end TiltedIsing.Impl.RG
