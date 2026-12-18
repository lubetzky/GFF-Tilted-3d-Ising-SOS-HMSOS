-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The single-scale absorbed multiplier at every scale: smoothness, grid decay, comparison

Steps (E0)–(E3) and the image comparison of sub-step (4) of the construction lemma,
stated PER SCALE: the absorbed single-scale multiplier `f̃_k(q)/D̄_ω(Mq)`,
`f̃_k = f_k (1+z)/(1+z χ̄_k)` (GMT17 (6.45); GMT20 (6.44)–(6.45); BM04 (2.32)–(2.38)), is `C^∞`
whenever `‖z‖ < 1`: the shell `f_k` vanishes for `|q| < c₀ 2^{-k-2}` (so the zero of the
dispersion is never seen), and `|z χ̄_k| ≤ ‖z‖ < 1` keeps the absorption denominator away from
zero. With the generic results of `GMT17PureLocalGridDecay` and `GMT17PureLocalImageComparison`
this gives the grid decay and the `O(L^{-2})` image comparison at every scale. The constants
depend on `(k, z)`; no uniformity in the scale is claimed here (that is the scaling argument of
sub-step (5)).

## Statement

* `irShell_eq_zero_of_lt` (PROVEN): `|q| < c₀/2^{k+2}` ⇒ `f_k(q) = 0`.
* `contDiff_shellMultiplier` (PROVEN): `c₀ > 0`, `‖z‖ < 1` ⇒ `shellMultiplier c0 k z w` is `C^∞`.
* `shellGridDecay_of_norm_lt_one` (PROVEN): `c₀ > 0`, `‖z‖ < 1` ⇒ `ShellGridDecay P c0 k z`.
* `norm_positionPropagator_sub_planar_le` (PROVEN): `c₀ > 0`, `‖z‖ < 1` ⇒ `∃ C', ∀ L ≥ 1, ∀ w x`,
 `|x₁|, |x₂| ≤ L/2 → ‖G^{(k,z)}_L(x) - Ĝ^{(k,z)}(x)‖ ≤ C'/L²`; `C'` depends on `P, c₀, k, z`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The single-scale shell vanishes near the origin. -/
theorem irShell_eq_zero_of_lt (hc : 0 < c0) (k : ℕ) {q : ℝ × ℝ}
    (hq : planeNorm q < c0 / 2 ^ (k + 2)) : P.irShell c0 k q = 0 := by
  have hq0 : 0 ≤ planeNorm q := planeNorm_nonneg q
  have hpow : (0 : ℝ) < 2 ^ (k + 2) := by positivity
  have h1 : 2 ^ (k + 2) * planeNorm q < c0 := by
    rw [lt_div_iff₀ hpow] at hq; linarith
  have e1 : 2 * ((2 : ℝ) ^ (k + 1) * planeNorm q) = 2 ^ (k + 2) * planeNorm q := by ring
  have e0 : 2 * ((2 : ℝ) ^ k * planeNorm q) ≤ 2 * ((2 : ℝ) ^ (k + 1) * planeNorm q) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    nlinarith
  have hA : 2 * ((2 : ℝ) ^ (k + 1) * planeNorm q) / c0 ≤ 1 := by
    rw [div_le_one hc, e1]; exact h1.le
  have hB : 2 * ((2 : ℝ) ^ k * planeNorm q) / c0 ≤ 1 :=
    le_trans (div_le_div_of_nonneg_right e0 hc.le) hA
  unfold irShell irCutoff irProfile
  rw [P.chi.eq_one _ hB, P.chi.eq_one _ hA, sub_self]

theorem contDiffAt_irCutoff (k : ℕ) {q₀ : ℝ × ℝ} (hq : q₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => P.irCutoff c0 k q) q₀ := by
  have hs : q₀.1 ^ 2 + q₀.2 ^ 2 ≠ 0 := by
    intro h0
    apply hq
    have h1 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
    have h2 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
    exact Prod.ext h1 h2
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => planeNorm q) q₀ := by
    unfold planeNorm
    exact ContDiffAt.sqrt (by fun_prop) hs
  unfold irCutoff irProfile
  exact P.chi.smooth.contDiffAt.comp q₀ (by fun_prop)

theorem irCutoff_mem (k : ℕ) (q : ℝ × ℝ) : 0 ≤ P.irCutoff c0 k q ∧ P.irCutoff c0 k q ≤ 1 :=
  ⟨P.chi.nonneg _, P.chi.le_one _⟩

/-- **Smoothness of the absorbed single-scale multiplier** (PROVEN). -/
theorem contDiff_shellMultiplier (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) :
    ContDiff ℝ ∞ (P.shellMultiplier c0 k z w) := by
  have hfun : P.shellMultiplier c0 k z w = fun q =>
      (P.irShell c0 k q : ℂ) * (1 + z) / (1 + z * (P.irCutoff c0 k q : ℂ)) /
        ((P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2)) := by
    funext q
    simp only [shellMultiplier, absorbedShell, dispersion_chart]
  rw [contDiff_iff_contDiffAt]
  intro q₀
  by_cases hq : q₀ = 0
  · subst hq
    have hev : P.shellMultiplier c0 k z w =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      have hopen : IsOpen {q : ℝ × ℝ | planeNorm q < c0 / 2 ^ (k + 2)} :=
        isOpen_lt continuous_planeNorm continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | planeNorm q < c0 / 2 ^ (k + 2)} := by
        simp only [Set.mem_ofPred_eq, planeNorm, Prod.fst_zero, Prod.snd_zero]
        norm_num; positivity
      filter_upwards [hopen.mem_nhds hmem] with q hq'
      rw [hfun]
      simp only [P.irShell_eq_zero_of_lt c0 hc k hq', Complex.ofReal_zero, zero_mul, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · rw [hfun]
    have hS : ContDiffAt ℝ ∞ (fun q => (P.irShell c0 k q : ℂ)) q₀ := by
      have h : ContDiffAt ℝ ∞ (fun q => P.irCutoff c0 k q - P.irCutoff c0 (k + 1) q) q₀ :=
        (P.contDiffAt_irCutoff c0 k hq).sub (P.contDiffAt_irCutoff c0 (k + 1) hq)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ h
    have hC : ContDiffAt ℝ ∞ (fun q => (P.irCutoff c0 k q : ℂ)) q₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ (P.contDiffAt_irCutoff c0 k hq)
    have hA : ContDiffAt ℝ ∞ (fun q => 1 + z * (P.irCutoff c0 k q : ℂ)) q₀ :=
      contDiffAt_const.add (contDiffAt_const.mul hC)
    have hA0 : 1 + z * (P.irCutoff c0 k q₀ : ℂ) ≠ 0 := by
      intro h0
      have hm := P.irCutoff_mem c0 k q₀
      have h1 : z * (P.irCutoff c0 k q₀ : ℂ) = -1 := by linear_combination h0
      have h2 : ‖z * (P.irCutoff c0 k q₀ : ℂ)‖ = 1 := by rw [h1]; simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1] at h2
      have : ‖z‖ * P.irCutoff c0 k q₀ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hm.2
      linarith
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        (P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2)) q₀ :=
      (contDiff_const.mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))).contDiffAt
    have hden0 : (P.sqrtDisc : ℂ) * (-Complex.I * q₀.1 + ((w : ℤ) : ℂ) * q₀.2) ≠ 0 := by
      have hD := P.norm_dispersion_chart w q₀
      rw [dispersion_chart] at hD
      intro h0
      rw [h0, norm_zero] at hD
      have hpos : 0 < planeNorm q₀ := by
        unfold planeNorm
        apply Real.sqrt_pos.mpr
        rcases lt_or_eq_of_le (add_nonneg (sq_nonneg q₀.1) (sq_nonneg q₀.2)) with h | h
        · exact h
        · exfalso; apply hq
          have h1 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
          have h2 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
          exact Prod.ext h1 h2
      have := mul_pos P.sqrtDisc_pos hpos
      linarith
    simp only [div_eq_mul_inv]
    exact ((hS.mul contDiffAt_const).mul (hA.inv hA0)).mul (hden.inv hden0)

/-- **The tree-line decay at every scale** (PROVEN, premises `c₀ > 0`, `‖z‖ < 1`). -/
theorem shellGridDecay_of_norm_lt_one (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    P.ShellGridDecay c0 k z :=
  P.shellGridDecay_of_contDiff c0 hc (P.contDiff_shellMultiplier c0 hc k hz)

/-- **The image-propagator comparison at every scale** (PROVEN, premises `c₀ > 0`, `‖z‖ < 1`). -/
theorem norm_positionPropagator_sub_planar_le (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ L : ℝ, 1 ≤ L → ∀ (w : ℤˣ) (x : ℝ × ℝ), |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖P.positionPropagator c0 L k z w x -
          shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) x‖ ≤ C' / L ^ 2 :=
  P.norm_positionPropagator_sub_planar_le_of_contDiff c0 hc (P.contDiff_shellMultiplier c0 hc k hz)

end GMT20Parameters

end TiltedIsing.Impl.Reference
