-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Common planar line envelopes in adapted momentum -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- In adapted momenta the absorbed multiplier depends on the velocities
only through the common scalar `sqrtDisc` whenever the radial profile is
shared. This equality also keeps the full complex dressing. -/
theorem absorbedShellMultiplier_change_parameters (P Q : GMT20Parameters)
    (hχ : P.chi = Q.chi) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (p : ℝ × ℝ) :
    (c : ℂ) * P.shellMultiplier c j z w (c • p) =
      ((Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) * Q.shellMultiplier 1 j z w p := by
  have hcut (k : ℕ) : P.irCutoff c k (c • p) = Q.irCutoff 1 k p := by
    rw [irCutoff, irCutoff, irProfile, irProfile, hχ, planeNorm_smul, abs_of_pos hc]
    congr 1
    field_simp [hc.ne']
  have hs : P.absorbedShell c j z (c • p) = Q.absorbedShell 1 j z p := by
    simp only [absorbedShell, irShell, hcut]
  have hD :
      P.dispersion w (P.chart (c • p)) =
        ((c * P.sqrtDisc / Q.sqrtDisc : ℝ) : ℂ) * Q.dispersion w (Q.chart p) := by
    rw [P.dispersion_chart, Q.dispersion_chart]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne']
  have hP : (P.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'
  have hQ : (Q.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [GMT20Parameters.shellMultiplier, GMT20Parameters.shellMultiplier, hs, hD]
  by_cases hD₀ : Q.dispersion w (Q.chart p) = 0
  · simp [hD₀]
  · push_cast
    field_simp [hP, hQ, hc', hD₀]

/-- Exact planar covariance transport for shared radial profiles in
determinant-one adapted coordinates. The prefactor includes the
two-dimensional Fourier Jacobian (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem absorbedPlanarShell_change_parameters (P Q : GMT20Parameters)
    (hχ : P.chi = Q.chi) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (P.shellMultiplier c j z w) x =
      ((c * Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) *
        shellInverseFourierInterpolation (Q.shellMultiplier 1 j z w) (c • x) := by
  have hmul : (fun q => (c : ℂ) * P.shellMultiplier c j z w (c • q)) =
      fun q => ((Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) * Q.shellMultiplier 1 j z w q :=
    funext (absorbedShellMultiplier_change_parameters P Q hχ hc j z w)
  rw [shellInverseFourierInterpolation_rescale _ c hc, hmul,
    shellInverseFourierInterpolation_const_mul, ← mul_assoc]
  push_cast
  ring

/-- A common planar line decay bound for a fixed radial profile and a
positive lower bound on the discriminant factor. The dimensionful shell
radius here is `c * 2⁻ʲ`, so no upper bound on `c` is needed. This applies
to the C.3 charts, which share the same radial profile. -/
theorem absorbedPlanarShell_decay_uniform_of_common_profile (Q : GMT20Parameters)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → Δ₀ ≤ P.sqrtDisc →
      ∀ {c : ℝ}, 0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ),
        let s := c * ((2 : ℝ) ^ j)⁻¹
        ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ ≤
          A * s * Real.exp (-a * √(s * ‖x‖)) := by
  obtain ⟨B, a, hB, ha, hdec⟩ := absorbedPlanarShell_decay Q (c := 1) zero_lt_one
  refine ⟨B * Q.sqrtDisc / Δ₀, a, by positivity [Q.sqrtDisc_pos], ha, ?_⟩
  intro P hχ hΔ c hc j z hz w x s
  let t : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hscale : t * ‖c • x‖ = s * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    dsimp only [s, t]
    ring
  have h := hdec j z hz w (c • x)
  change _ ≤ B * t * Real.exp (-a * √(t * ‖c • x‖)) at h
  rw [hscale] at h
  rw [absorbedPlanarShell_change_parameters P Q hχ hc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity [P.sqrtDisc_pos, Q.sqrtDisc_pos])]
  calc
    _ ≤ (c * Q.sqrtDisc / P.sqrtDisc) * (B * t * Real.exp (-a * √(s * ‖x‖))) :=
      mul_le_mul_of_nonneg_left h (by positivity [P.sqrtDisc_pos, Q.sqrtDisc_pos])
    _ ≤ (c * Q.sqrtDisc / Δ₀) * (B * t * Real.exp (-a * √(s * ‖x‖))) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity [Q.sqrtDisc_pos]) hΔ₀ hΔ) (by positivity)
    _ = _ := by dsimp only [s, t]; ring

/-- The position derivative has a common envelope on the same family
and gains one power of the dimensionful shell radius. -/
theorem absorbedPlanarShell_fderiv_decay_uniform_of_common_profile (Q : GMT20Parameters)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → Δ₀ ≤ P.sqrtDisc →
      ∀ {c : ℝ}, 0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ),
        let s := c * ((2 : ℝ) ^ j)⁻¹
        ‖fderiv ℝ (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) x‖ ≤
          A * s ^ 2 * Real.exp (-a * √(s * ‖x‖)) := by
  obtain ⟨B, a, hB, ha, hdec⟩ := absorbedPlanarShell_fderiv_decay Q (c := 1) zero_lt_one
  refine ⟨B * Q.sqrtDisc / Δ₀, a, by positivity [Q.sqrtDisc_pos], ha, ?_⟩
  intro P hχ hΔ c hc j z hz w x s
  let t : ℝ := ((2 : ℝ) ^ j)⁻¹
  let b : ℝ := c * Q.sqrtDisc / P.sqrtDisc
  have hb : 0 < b := by dsimp [b]; positivity [P.sqrtDisc_pos, Q.sqrtDisc_pos]
  letI : Invertible (b : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hb.ne')
  let G := shellInverseFourierInterpolation (Q.shellMultiplier 1 j z w)
  have hE : shellInverseFourierInterpolation (P.shellMultiplier c j z w) =
      (b : ℂ) • (fun y => G (c • y)) :=
    funext (absorbedPlanarShell_change_parameters P Q hχ hc j z w)
  have hscale : t * ‖c • x‖ = s * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    dsimp only [s, t]
    ring
  have h := hdec j z hz w (c • x)
  change ‖fderiv ℝ G (c • x)‖ ≤ B * t ^ 2 * Real.exp (-a * √(t * ‖c • x‖)) at h
  rw [hscale] at h
  rw [hE, fderiv_const_smul_of_invertible, fderiv_comp_smul, norm_smul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hc.le]
  have hb' : b ≤ c * Q.sqrtDisc / Δ₀ :=
    div_le_div_of_nonneg_left (by positivity [Q.sqrtDisc_pos]) hΔ₀ hΔ
  calc
    _ ≤ (c * Q.sqrtDisc / Δ₀) * (c * (B * t ^ 2 * Real.exp (-a * √(s * ‖x‖)))) :=
      mul_le_mul hb' (mul_le_mul_of_nonneg_left h hc.le) (by positivity) (hb.le.trans hb')
    _ = _ := by dsimp only [s, t]; ring

end TiltedIsing.Impl.Reference.Packet7R1
