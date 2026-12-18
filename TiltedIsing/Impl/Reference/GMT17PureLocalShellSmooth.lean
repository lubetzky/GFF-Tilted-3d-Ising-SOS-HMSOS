-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Smoothness and support of the first-shell multiplier

A first ingredient of the tree-line decay (e) of the cluster bound (sub-step (3) of the
construction lemma ) and of the image comparison (4): the first-shell multiplier
`s_ω(q) = f_0(q)/D̄_ω(Mq)` (GMT20 (6.6), (4.6), arXiv:1904.07526) is a `C^∞` function of the
adapted momentum `q ∈ ℝ²`, supported in the annulus `c₀/4 < |q| < c₀`. It is therefore a Schwartz
function, and its inverse Fourier transform decays faster than any power; that decay, via the
antiperiodic image (Poisson) identity, is the route to `FirstShellGridDecay` (NOT done here).

## Statement

* `shellMultiplier_zero_eq` (PROVEN): `s_ω(q) = f_0(q) / (√Δ (-i q₁ + ω q₂))`.
* `contDiff_shellMultiplier_zero` (PROVEN): for `c₀ > 0`, `q ↦ s_ω(q)` is `C^∞` on `ℝ × ℝ`.
* `shellMultiplier_zero_eq_zero` (PROVEN): `s_ω(q) = 0` unless `c₀/4 < |q| < c₀`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

theorem shellMultiplier_zero_eq (w : ℤˣ) (q : ℝ × ℝ) :
    P.shellMultiplier c0 0 0 w q =
      (P.irShell c0 0 q : ℂ) / ((P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2)) := by
  simp [shellMultiplier, absorbedShell, dispersion_chart]

theorem irShell_zero_eq_zero_of_le (hc : 0 < c0) {q : ℝ × ℝ} (hq : c0 ≤ planeNorm q) :
    P.irShell c0 0 q = 0 := by
  unfold irShell irCutoff irProfile
  have h1 : 2 ≤ 2 * ((2 : ℝ) ^ 0 * planeNorm q) / c0 := by
    rw [le_div_iff₀ hc]; norm_num; linarith
  have h2 : 2 ≤ 2 * ((2 : ℝ) ^ (0 + 1) * planeNorm q) / c0 := by
    rw [le_div_iff₀ hc]; norm_num; nlinarith [planeNorm_nonneg q]
  rw [P.chi.eq_zero _ h1, P.chi.eq_zero _ h2, sub_self]

/-- **Support of the first-shell multiplier** (PROVEN). -/
theorem shellMultiplier_zero_eq_zero (hc : 0 < c0) (w : ℤˣ) {q : ℝ × ℝ}
    (hq : planeNorm q ≤ c0 / 4 ∨ c0 ≤ planeNorm q) : P.shellMultiplier c0 0 0 w q = 0 := by
  rw [shellMultiplier_zero_eq]
  rcases hq with hq | hq
  · have h0 : P.irShell c0 0 q = 0 := by
      by_contra hne
      exact absurd ((P.irShell_zero_bound c0 hc q).2 hne) (not_lt.mpr hq)
    simp [h0]
  · simp [P.irShell_zero_eq_zero_of_le c0 hc hq]

theorem continuous_planeNorm : Continuous planeNorm := by
  unfold planeNorm; fun_prop

theorem contDiffAt_irShell_zero {q₀ : ℝ × ℝ} (hq : q₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => P.irShell c0 0 q) q₀ := by
  have hs : q₀.1 ^ 2 + q₀.2 ^ 2 ≠ 0 := by
    intro h0
    apply hq
    have h1 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
    have h2 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
    exact Prod.ext h1 h2
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => planeNorm q) q₀ := by
    unfold planeNorm
    exact ContDiffAt.sqrt (by fun_prop) hs
  unfold irShell irCutoff irProfile
  have hχ := P.chi.smooth
  exact (hχ.contDiffAt.comp q₀ (by fun_prop)).sub (hχ.contDiffAt.comp q₀ (by fun_prop))

/-- **Smoothness of the first-shell multiplier** (PROVEN). -/
theorem contDiff_shellMultiplier_zero (hc : 0 < c0) (w : ℤˣ) :
    ContDiff ℝ ∞ (P.shellMultiplier c0 0 0 w) := by
  rw [contDiff_iff_contDiffAt]
  intro q₀
  by_cases hq : q₀ = 0
  · subst hq
    have hev : P.shellMultiplier c0 0 0 w =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      have hopen : IsOpen {q : ℝ × ℝ | planeNorm q < c0 / 4} :=
        isOpen_lt continuous_planeNorm continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | planeNorm q < c0 / 4} := by
        simp only [Set.mem_ofPred_eq, planeNorm, Prod.fst_zero, Prod.snd_zero]
        norm_num; linarith
      filter_upwards [hopen.mem_nhds hmem] with q hq'
      exact P.shellMultiplier_zero_eq_zero c0 hc w (Or.inl (le_of_lt hq'))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hfun : P.shellMultiplier c0 0 0 w = fun q =>
        (P.irShell c0 0 q : ℂ) / ((P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2)) :=
      funext fun q => P.shellMultiplier_zero_eq c0 w q
    rw [hfun]
    have hnum : ContDiffAt ℝ ∞ (fun q => (P.irShell c0 0 q : ℂ)) q₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ (P.contDiffAt_irShell_zero c0 hq)
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        (P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2)) q₀ :=
      (contDiff_const.mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))).contDiffAt
    simp only [div_eq_mul_inv]
    refine hnum.mul (hden.inv ?_)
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

end GMT20Parameters

end TiltedIsing.Impl.Reference
