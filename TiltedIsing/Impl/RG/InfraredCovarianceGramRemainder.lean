-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # Gram bound for the actual nonlinear-minus-linear covariance

Quadratic Taylor cancellation gives an L¹ multiplier norm of order `s_j²`
and hence two Gram vector norms of order `s_j` (the proof of Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Dilation of the source's unnormalized remainder symbol contributes
exactly the two-dimensional Fourier measure factor. -/
theorem shellMultiplierRemainder_integral_norm_rescale (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) :
    (∫ q, ‖shellMultiplier D j flavor q - linearShellMultiplier D j flavor q‖) =
      infraredScale D j ^ 2 * ∫ q, ‖rescaledShellMultiplierRemainder D j flavor q‖ := by
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖shellMultiplier D j flavor q - linearShellMultiplier D j flavor q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  have he : (fun q => ‖rescaledShellMultiplierRemainder D j flavor q‖) =
      fun q => ‖shellMultiplier D j flavor (s • q) - linearShellMultiplier D j flavor (s • q)‖ := rfl
  rw [he, hscale]
  change _ = s ^ 2 * ((s ^ 2)⁻¹ * _)
  field_simp

/-- Uniform L¹ estimate of the actual remainder multiplier. -/
theorem shellMultiplierRemainder_uniform_integral_norm (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      (∫ q, ‖shellMultiplier D j flavor q - linearShellMultiplier D j flavor q‖) ≤
        C * infraredScale D j ^ 2 := by
  obtain ⟨A, hA, hb⟩ := shellMultiplier_sub_linear_uniform_bound D
  let K := Metric.closedBall (0 : ℝ × ℝ) 2
  let C := A * ((volume K).toReal + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j flavor
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D j • q) :=
    contDiff_id.const_smul _
  have hsm : ContDiff ℝ ∞ (rescaledShellMultiplierRemainder D j flavor) :=
    ((shellMultiplier_contDiff D j flavor).comp hmap).sub
      ((linearShellMultiplier_contDiff D j flavor).comp hmap)
  have hsup : Function.support (rescaledShellMultiplierRemainder D j flavor) ⊆ K := by
    intro q hq
    have hmem : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2 := by
      by_contra hn
      exact hq (rescaledShellMultiplierRemainder_eq_zero_of_not_mem_common_annulus D j flavor q hn)
    exact Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using (momentumProductNorm_le q).trans hmem.2)
  have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
    (isCompact_closedBall (0 : ℝ × ℝ) 2) hsup A hA.le
    (fun q => hb j flavor (infraredScale D j • q))
  change (∫ q, ‖rescaledShellMultiplierRemainder D j flavor q‖) ≤ A * (volume K).toReal at hbound
  rw [shellMultiplierRemainder_integral_norm_rescale]
  calc
    _ ≤ infraredScale D j ^ 2 * (A * (volume K).toReal) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ ≤ C * infraredScale D j ^ 2 := by dsimp [C]; nlinarith [sq_nonneg (infraredScale D j)]

/-- Inverse Fourier transformation respects the actual integrable
multiplier difference. -/
theorem shellInverseFourier_sub {m n : ℝ × ℝ → ℂ}
    (hm : Integrable m) (hn : Integrable n) :
    shellInverseFourier (fun q => m q - n q) =
      fun x => shellInverseFourier m x - shellInverseFourier n x := by
  funext x
  have hint (f : ℝ × ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun q => f q * Complex.exp
        (Complex.I * ((q.1 * x.1 + q.2 * x.2 : ℝ) : ℂ))) := by
    apply hf.mul_bdd
    · fun_prop
    · filter_upwards with q
      exact (Complex.norm_exp_I_mul_ofReal _).le
  simp only [shellInverseFourier, sub_mul, ← Measure.volume_eq_prod]
  rw [integral_sub (hint m hm) (hint n hn), smul_sub]

/-- Both annular Gram vector norms for `g-g^lin` are at most `C s_j`.
The represented kernel is the actual difference of the two covariances. -/
theorem shellCovarianceRemainder_uniform_gram (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasInfraredGramRepresentation D j
        (fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x)
        (C * infraredScale D j) := by
  obtain ⟨B, hB, hbound⟩ := shellMultiplierRemainder_uniform_integral_norm D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨Real.sqrt (N * B), Real.sqrt_pos.mpr (mul_pos hN hB), ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hm := shellMultiplier_integrable D j flavor
  have hn := linearShellMultiplier_integrable D j flavor
  have h := shellInverseFourier_hasGram_of_integral_norm_le D j
    (fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q)
    (hm.sub hn) (fun q hq => by
      rw [shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq,
        linearShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq, sub_self])
    (B * infraredScale D j ^ 2) (mul_nonneg hB.le (sq_nonneg _)) (hbound j flavor)
  rw [shellInverseFourier_sub hm hn] at h
  have he : Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * (B * infraredScale D j ^ 2)) =
      Real.sqrt (N * B) * infraredScale D j := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  rw [he] at h
  exact h

end TiltedIsing.Impl.RG
