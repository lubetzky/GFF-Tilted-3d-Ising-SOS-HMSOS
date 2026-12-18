-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
public import TiltedIsing.Impl.RG.JetKernelOneStepAdaptedSampling
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The first moment supplied by the source-anchored spatial reserve -/

public section

namespace TiltedIsing.Impl.RG

/-- A spare positive exponent in the anchored weight pays for the scaled
displacement as well as the loss in a shifted shell's decay estimate.
The same payment works for a displaced residual Gram vector by taking
`c = 0` (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellSite_displacement_mul_exp_le_anchoredWeight
    {n : ℕ} (x : Fin n → ℤ × ℤ) (i : Fin n) {c a s : ℝ}
    (hc : 0 ≤ c) (ha : 0 < a) (hs : 0 ≤ s) :
    (s * ‖jetShellSite (x i)‖) * Real.exp (c * Real.sqrt (s * ‖jetShellSite (x i)‖)) ≤
      (2 / a ^ 2) * jetPositionWeight ((c + a) * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 x) := by
  let t := s * ‖jetShellSite (x i)‖
  have ht : 0 ≤ t := mul_nonneg hs (norm_nonneg _)
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg t))
  rw [mul_pow, Real.sq_sqrt ht] at h
  have hcoeff : t ≤ (2 / a ^ 2) * Real.exp (a * Real.sqrt t) := by
    have hexp : a ^ 2 * t / 2 ≤ Real.exp (a * Real.sqrt t) :=
      (by linarith [mul_nonneg ha.le (Real.sqrt_nonneg t)] :
        a ^ 2 * t / 2 ≤ 1 + a * Real.sqrt t + a ^ 2 * t / 2).trans h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha), mul_comm t]
    simpa only [mul_comm (Real.exp (a * Real.sqrt t)) 2] using hexp
  change t * Real.exp (c * Real.sqrt t) ≤ _
  calc
    _ ≤ ((2 / a ^ 2) * Real.exp (a * Real.sqrt t)) * Real.exp (c * Real.sqrt t) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
    _ = (2 / a ^ 2) * Real.exp ((c + a) * Real.sqrt t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_sourceShellSite_displacement_le_anchoredWeight x i (add_nonneg hc ha.le) hs)
      (by positivity)

/-- The centered bilinear phase gains one scale on the actual low-field
cutoff, with the first moment of the two field positions relative to the
source. This is the phase used to test retained external legs
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceBilinearRetainedPhase_sub_one_le_of_externalCutoff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (p q : ℂ) (u v : ℤ × ℤ)
    (hp : jetAdaptedExternalCutoff D j (p.re, p.im) ≠ 0)
    (hq : jetAdaptedExternalCutoff D j (q.re, q.im) ≠ 0) :
    ‖Complex.exp (Complex.I *
        ((inner ℝ p (jetShellSite u) - inner ℝ q (jetShellSite v) : ℝ) : ℂ)) - 1‖ ≤
      (‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j)) *
        (‖jetShellSite u‖ + ‖jetShellSite v‖) := by
  have hR (z : ℂ) (hz : jetAdaptedExternalCutoff D j (z.re, z.im) ≠ 0) :
      ‖z‖ ≤ ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) :=
    (jetShell_norm_le_adaptedMomentumInverse D z).trans
      (mul_le_mul_of_nonneg_left
        (renormalizedExternalCutoff_euclidean_support D.shell j _ hz).le (norm_nonneg _))
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sub_le _ _).trans ?_)
  rw [mul_add]
  exact add_le_add
    ((norm_inner_le_norm p (jetShellSite u)).trans (mul_le_mul_of_nonneg_right (hR p hp) (norm_nonneg _)))
    ((norm_inner_le_norm q (jetShellSite v)).trans (mul_le_mul_of_nonneg_right (hR q hq) (norm_nonneg _)))

end TiltedIsing.Impl.RG
