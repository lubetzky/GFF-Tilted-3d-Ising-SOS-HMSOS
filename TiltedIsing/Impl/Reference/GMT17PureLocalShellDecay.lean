-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-!
# Decay of the planar first-shell propagator

Step (E2) of the tree-line decay (e) of the cluster bound (sub-step (3) of the construction lemma
): the planar (infinite-volume) first-shell propagator
`Ĝ_ω(y) = (2π)^{-2} ∫ s_ω(q) e^{i q·y} dq` (`RG.shellInverseFourierInterpolation`) of the smooth,
compactly supported multiplier `s_ω = f_0/D̄_ω` decays like `(1+|y₁|)^{-2}(1+|y₂|)^{-2}`. The proof
is repeated integration by parts in the Fourier integral, `RG.fourierIteratedIntegrationByPartsBound`
(standard; e.g. L. Grafakos, *Classical Fourier Analysis*, §2.2).

## Statement

* `planarShell_decay` (PROVEN): for `c₀ > 0` and `ω`, there is `C ≥ 0` with
 `‖Ĝ_ω(y)‖ (1+|y₁|)² (1+|y₂|)² ≤ C` for all `y ∈ ℝ²`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

theorem hasCompactSupport_shellMultiplier_zero (hc : 0 < c0) (w : ℤˣ) :
    HasCompactSupport (P.shellMultiplier c0 0 0 w) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  apply hq
  apply P.shellMultiplier_zero_eq_zero c0 hc w (Or.inr _)
  rw [Prod.norm_def] at hlt
  rcases le_max_iff.mp (le_of_lt hlt) with h | h
  · exact h.trans ((Real.norm_eq_abs _).le.trans (abs_fst_le_planeNorm q))
  · exact h.trans ((Real.norm_eq_abs _).le.trans (abs_snd_le_planeNorm q))

omit P c0 in
/-- **Decay of a planar propagator** (PROVEN): the inverse Fourier interpolation of a smooth,
compactly supported multiplier decays like `(1+|y₁|)^{-2}(1+|y₂|)^{-2}`. -/
theorem planar_decay_of_contDiff {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hcs : HasCompactSupport m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation m y‖ * ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2) ≤ C := by
  have hderiv : ∀ k : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ k m q‖)
      (volume : Measure (ℝ × ℝ)) := fun k =>
    ((hm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
      (hcs.iteratedFDeriv k).norm
  set F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ m
  have hb (n : ℕ) (v : ℝ × ℝ) : ∃ B : ℝ, ∀ w' : ℝ × ℝ,
      |(momentumPairingCLM v) w'| ^ n * ‖F w'‖ ≤ B := by
    refine ⟨‖v‖ ^ n * (2 * Real.pi * ‖momentumPairingCLM‖) ^ 0 * (2 * 0 + 2) ^ n *
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
          ∫ q : ℝ × ℝ, ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖ ∂(volume : Measure (ℝ × ℝ)),
      fun w' => ?_⟩
    have h := fourierIteratedIntegrationByPartsBound m n hm hderiv v w'
    rwa [norm_iteratedFDeriv_zero] at h
  obtain ⟨B0, hB0⟩ := hb 0 (1, 0)
  obtain ⟨B1, hB1⟩ := hb 4 (1, 0)
  obtain ⟨B2, hB2⟩ := hb 4 (0, 1)
  have hB0' : 0 ≤ B0 := le_trans (by positivity) (hB0 0)
  have hB1' : 0 ≤ B1 := le_trans (by positivity) (hB1 0)
  have hB2' : 0 ≤ B2 := le_trans (by positivity) (hB2 0)
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * (4 * (2 * B0 + (2 * Real.pi) ^ 4 * (B1 + B2))), by positivity,
    fun y => ?_⟩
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
  have k0 := hB0 w'
  have k1 := hB1 w'
  have k2 := hB2 w'
  rw [e1] at k1
  rw [e2] at k2
  simp only [pow_zero, one_mul] at k0
  set a := |y.1|
  set b := |y.2|
  have ha : 0 ≤ a := abs_nonneg _
  have hbb : 0 ≤ b := abs_nonneg _
  have hpoly : (1 + a) ^ 2 * (1 + b) ^ 2 ≤ 4 * (2 + a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a * b),
      sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1), mul_nonneg ha hbb]
  have ha4 : a ^ 4 * ‖F w'‖ ≤ (2 * Real.pi) ^ 4 * B1 := by
    rw [h1, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k1 (by positivity)
  have hb4 : b ^ 4 * ‖F w'‖ ≤ (2 * Real.pi) ^ 4 * B2 := by
    rw [h2, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k2 (by positivity)
  rw [hG, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖F w'‖ * ((1 + a) ^ 2 * (1 + b) ^ 2) ≤ ‖F w'‖ * (4 * (2 + a ^ 4 + b ^ 4)) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 4 * (2 * ‖F w'‖ + a ^ 4 * ‖F w'‖ + b ^ 4 * ‖F w'‖) := by ring
    _ ≤ 4 * (2 * B0 + (2 * Real.pi) ^ 4 * B1 + (2 * Real.pi) ^ 4 * B2) := by gcongr
    _ = 4 * (2 * B0 + (2 * Real.pi) ^ 4 * (B1 + B2)) := by ring

/-- **Decay of the planar first-shell propagator** (PROVEN). -/
theorem planarShell_decay (hc : 0 < c0) (w : ℤˣ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ *
        ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2) ≤ C :=
  planar_decay_of_contDiff (P.contDiff_shellMultiplier_zero c0 hc w)
    (P.hasCompactSupport_shellMultiplier_zero c0 hc w)

end GMT20Parameters

end TiltedIsing.Impl.Reference
