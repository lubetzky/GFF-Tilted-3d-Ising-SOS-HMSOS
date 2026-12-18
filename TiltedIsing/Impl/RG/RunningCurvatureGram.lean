-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureSpatial
public import TiltedIsing.Impl.RG.InfraredCovarianceGramShell
import Mathlib.Tactic

/-! # Gram transfer of the relative curvature gain

Equal-modulus factorization gives squared vector norms of order `r s`,
where `r=s/Z`, from the actual difference multiplier (the proof of Lemma 5.20 [`lem:running-curvature`]).
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The Fourier measure contributes two powers of the shell scale and
the difference multiplier contributes `r/s`. -/
theorem RunningCurvatureShellBounds.difference_integral_norm_rescale
    {δ A B K R : ℝ} {S : RunningCurvatureShell}
    (h : RunningCurvatureShellBounds δ A B K R S) (hδ : 0 < δ)
    (s : ℝ) (hs : 0 < s) :
    (∫ q, ‖S.difference s q‖) = S.ratio * s * ∫ q, ‖S.error q‖ := by
  have hdil := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖S.difference s q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hdil
  have heq : (fun q => ‖S.difference s (s • q)‖) =
      fun q => (S.ratio / s) * ‖S.error q‖ := by
    funext q
    rw [h.difference_eq_error hδ]
    simp only [smul_smul, inv_mul_cancel₀ hs.ne', mul_inv_cancel₀ hs.ne', one_smul,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg h.ratio_nonneg hs.le)]
  rw [heq, integral_const_mul] at hdil
  simp only [smul_eq_mul] at hdil
  have hh := congrArg (fun t : ℝ => s ^ 2 * t) hdil
  have hc : s ^ 2 * ((s ^ 2)⁻¹ * ∫ q, ‖S.difference s q‖) =
      ∫ q, ‖S.difference s q‖ := by field_simp
  rw [hc] at hh
  rw [← hh]
  field_simp
  <;> ring

/-- Actual annular-L² Gram vectors for the difference. The bound is
`C√(r s)` on each vector, equivalently `C² r s` on squared norms.
-/
theorem runningCurvatureDifference_uniform_gram
    (δ A B K R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j : ℕ) (S : RunningCurvatureShell),
      RunningCurvatureShellBounds δ A B K R S →
      HasInfraredGramRepresentation D j
        (shellInverseFourier (S.difference (infraredScale D j)))
        (C * Real.sqrt (S.ratio * infraredScale D j)) := by
  obtain ⟨P, T, hP, hT, hj⟩ := runningCurvatureErrorSymbol_uniform_jets δ A B K R hδ hA hB hK hR
  let Q := Metric.closedBall (0 : ℝ × ℝ) 2
  let V := P * ((volume Q).toReal + 1)
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hV : 0 < V := by dsimp [V]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨Real.sqrt (N * V), by positivity, ?_⟩
  intro D j S hS
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have heint : (∫ q, ‖S.error q‖) ≤ V := by
    have hj₀ (q : ℝ × ℝ) : ‖S.error q‖ ≤ P := by
      have hh := hj S.cut S.linear S.quadratic hS.cut_smooth hS.linear_smooth hS.quadratic_smooth
        hS.cut_support hS.cut_jets hS.denominator S.ratio hS.ratio_nonneg hS.ratio_le_one hS.ratio_small q 0 0
      simpa only [RunningCurvatureShell.error, shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
        Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hh
    have hh := infraredDirectionalJet_integral_le (hS.error_smooth hδ) (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) 2) (S.error_support hS.cut_support) P hP.le hj₀
    change (∫ q, ‖S.error q‖) ≤ P * (volume Q).toReal at hh
    exact hh.trans (by dsimp [V]; nlinarith)
  have hm : Integrable (S.difference s) := (hS.difference_smooth hδ s).continuous.integrable_of_hasCompactSupport
    (hS.difference_compactSupport hδ s hs)
  have hb : (∫ q, ‖S.difference s q‖) ≤ V * S.ratio * s := by
    rw [hS.difference_integral_norm_rescale hδ s hs]
    nlinarith [mul_le_mul_of_nonneg_left heint (mul_nonneg hS.ratio_nonneg hs.le)]
  have hsupp : ∀ q, q ∉ infraredMomentumAnnulus D j → S.difference s q = 0 := by
    intro q hq
    by_contra hn
    have hcut : S.cut (s⁻¹ • q) ≠ 0 := by
      intro hz
      exact hn (by simp [RunningCurvatureShell.difference, hz])
    have hw := hS.cut_support hcut
    change 1 / 2 ≤ momentumNorm (s⁻¹ • q) ∧ momentumNorm (s⁻¹ • q) ≤ 2 at hw
    have hnorm : momentumNorm (s⁻¹ • q) = s⁻¹ * momentumNorm q :=
      momentumNorm_scale q s⁻¹ (inv_pos.mpr hs)
    rw [hnorm] at hw
    have h₁ := mul_le_mul_of_nonneg_left hw.1 hs.le
    have h₂ := mul_le_mul_of_nonneg_left hw.2 hs.le
    simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h₁ h₂
    exact hq ⟨by dsimp [s] at h₁; linarith, by dsimp [s] at h₂; linarith⟩
  have hg := shellInverseFourier_hasGram_of_integral_norm_le D j (S.difference s)
    hm hsupp (V * S.ratio * s) (mul_nonneg (mul_nonneg hV.le hS.ratio_nonneg) hs.le) hb
  have heq : Real.sqrt (N * (V * S.ratio * s)) =
      Real.sqrt (N * V) * Real.sqrt (S.ratio * s) := by
    rw [← Real.sqrt_mul (mul_pos hN hV).le]
    congr 1
    ring
  rw [heq] at hg
  exact hg

end TiltedIsing.Impl.RG
