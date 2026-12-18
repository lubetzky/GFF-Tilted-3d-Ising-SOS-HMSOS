-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativePropagator
import Mathlib.Tactic

/-!
# On-site value contractions on the reference torus

Central inversion pairs the antiperiodic shell momenta. Since the
absorbed cutoff is even and the dispersion is odd, each same-point
value covariance vanishes. These are all possible contractions inside
a single prescribed quartic endpoint. See the proof of Lemma 5.22 [`lem:reference-history-derivatives`] and
GMT20 §6.4.1 (arXiv:1904.07526).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

private def invertAntiperiodic (n : ℤ × ℤ) : ℤ × ℤ :=
  (-n.1 - 1, -n.2 - 1)

private theorem invertAntiperiodic_involutive : Function.Involutive invertAntiperiodic := by
  intro n
  apply Prod.ext <;> simp [invertAntiperiodic]

private theorem adaptedMode_invertAntiperiodic (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (invertAntiperiodic n) = -adaptedMode L n := by
  apply Prod.ext <;> simp [adaptedMode, invertAntiperiodic] <;> ring

private theorem planeNorm_neg (q : ℝ × ℝ) : planeNorm (-q) = planeNorm q := by
  simp [planeNorm]

private theorem invertAntiperiodic_mem_irModes (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {n : ℤ × ℤ} (hn : n ∈ irModes c0 L) : invertAntiperiodic n ∈ irModes c0 L := by
  by_contra h
  have hl := le_planeNorm_of_not_mem_irModes hc hL h
  rw [adaptedMode_invertAntiperiodic, planeNorm_neg] at hl
  exact (not_lt_of_ge hl) ((Finset.mem_filter.mp hn).2)

/-- The absorbed single-scale covariance symbol is odd in adapted momentum. -/
theorem shellMultiplier_neg (k : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) :
    P.shellMultiplier c0 k z w (-q) = -P.shellMultiplier c0 k z w q := by
  have hd : P.dispersion w (P.chart (-q)) = -P.dispersion w (P.chart q) := by
    simp only [dispersion_chart, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    ring
  rw [shellMultiplier, hd, div_neg, shellMultiplier]
  simp only [absorbedShell, irShell, irCutoff, planeNorm_neg]

/-- The shell value propagator vanishes at displacement zero at every scale. -/
theorem positionPropagator_at_zero_eq_zero (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (k : ℕ) (z : ℂ) (w : ℤˣ) :
    P.positionPropagator c0 L k z w 0 = 0 := by
  classical
  have hsum : (∑ n ∈ irModes c0 L, P.shellMultiplier c0 k z w (adaptedMode L n)) = 0 := by
    apply Finset.sum_involution (fun n _ => invertAntiperiodic n)
    · intro n _
      rw [adaptedMode_invertAntiperiodic, P.shellMultiplier_neg, add_neg_cancel]
    · intro n _ _ hn
      have he := congrArg Prod.fst hn
      simp only [invertAntiperiodic] at he
      omega
    · intro n hn
      exact invertAntiperiodic_mem_irModes c0 hc hL hn
    · intro n _
      exact invertAntiperiodic_involutive n
  simp [positionPropagator, momentumPairing, hsum]

/-- The derivative-site covariance vanishes between value fields of
either chirality at a common grid point. -/
theorem derivativeSiteCov_samePoint_value_eq_zero (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) (j : Fin N × Fin N) (w w' : ℤˣ) :
    siteCov (derivativeBlack c0 L N) (derivativeWhite c0 L N) (P.shellCovariance c0 L k z)
      (derivativeEquiv N ((j, w), 0)) (derivativeEquiv N ((j, w'), 0)) = 0 := by
  rw [P.derivativeSiteCov_eq_position c0 hL.ne' hN]
  dsimp only
  split_ifs <;> try rfl
  rw [sub_self]
  have he : P.derivativePropagator c0 L k z w 0 0 = P.positionPropagator c0 L k z w 0 := by
    simp [derivativePropagator, derivativeMomentum, positionPropagator]
  rw [he, P.positionPropagator_at_zero_eq_zero c0 hc hL]

end TiltedIsing.Impl.Reference.GMT20Parameters
