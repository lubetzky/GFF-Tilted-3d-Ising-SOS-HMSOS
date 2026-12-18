-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusSpectralBounds
public import TiltedIsing.Impl.RG.InfraredTorusCovolume
public import TiltedIsing.Impl.RG.InfraredTorusShellGram
import Mathlib.Tactic

/-! # Scale bound for the Gram vectors of the actual image kernel

Corollary 5.35 [`cor:infrared-torus`]; the proof of Corollary 5.35 [`cor:infrared-torus`]. The hypotheses below express geometric
bounds on the direct periods. Spectral counting, counting normalization,
and Fourier identification are all derived, rather than assumed.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The squared Gram scale bound for the actual image covariance,
under direct-period geometric bounds. This helper does not replace the
corollary's basis formulation or its remainder and spatial clauses. -/
theorem shellCovariance_torus_image_gram_of_period_bounds
    (D : InfraredShellData) (B b cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (γ₁ γ₂ : Γ) (n : ℝ), 0 < n →
      Function.Injective (fun p : ℝ × ℝ =>
        (momentumPairing p (γ₁.val.1, γ₁.val.2), momentumPairing p (γ₂.val.1, γ₂.val.2))) →
      (∀ p : ℝ × ℝ,
        |momentumPairing p (γ₁.val.1, γ₁.val.2)| ≤ B * n * momentumNorm p ∧
        |momentumPairing p (γ₂.val.1, γ₂.val.2)| ≤ B * n * momentumNorm p) →
      (∀ γ : Γ, γ.val ≠ 0 → b * n ≤ momentumNorm (γ.val.1, γ.val.2)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
      ∀ j flavor, cstar ≤ n * infraredScale D j →
      let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
        infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
      let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
      ∃ A W : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
        (∀ x y, infraredTorusImageCovariance Γ τ (shellCovariance D j flavor) (x - y) =
          ⟪A x, W y⟫_ℂ) ∧
        (∀ x, ‖A x‖ ^ 2 ≤ C * infraredScale D j) ∧
        (∀ y, ‖W y‖ ^ 2 ≤ C * infraredScale D j) := by
  obtain ⟨C₀, hC₀, hm⟩ := shellMultiplier_uniform_sup D
  let V := 4 / b ^ 2
  let K := (2 * B / Real.pi + cstar⁻¹) ^ 2
  have hV : 0 < V := by dsimp [V]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨V * K * C₀, by positivity, ?_⟩
  intro Γ inst γ₁ γ₂ n hn hsep hpair hperiod τ hτ j flavor hstop point v
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  let S := Finset.univ.filter (fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ => momentumNorm (point χ) ≤ 2 * s)
  have hcS : (S.card : ℝ) ≤ (B * n * (2 * s) / Real.pi + 1) ^ 2 :=
    infraredTorus_actual_frequency_ball_card Γ τ hτ γ₁ γ₂ hsep B n (2 * s)
      hB hn.le (by positivity) hpair S (fun χ hχ => (Finset.mem_filter.mp hχ).2)
  have hnorm : v * n ^ 2 ≤ V :=
    infraredTorus_normalization_of_separation Γ b n hb hn hperiod
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hunit : 1 ≤ cstar⁻¹ * (n * s) := by
    exact (one_le_div hc).mpr hstop |>.trans_eq (by ring)
  have hbase : B * n * (2 * s) / Real.pi + 1 ≤
      (2 * B / Real.pi + cstar⁻¹) * (n * s) := by
    calc
      _ = (2 * B / Real.pi) * (n * s) + 1 := by ring
      _ ≤ _ := by nlinarith
  have hmass : v * S.card ≤ V * K * s ^ 2 := by
    calc
      _ ≤ v * ((2 * B / Real.pi + cstar⁻¹) * (n * s)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcS.trans (pow_le_pow_left₀ (by positivity) hbase 2)) hv
      _ = (v * n ^ 2) * K * s ^ 2 := by dsimp [K]; ring
      _ ≤ _ := by gcongr
  have hsum : (∑ χ, ‖shellMultiplier D j flavor (point χ)‖) =
      ∑ χ ∈ S, ‖shellMultiplier D j flavor (point χ)‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro χ hχ hnχ
    have hlarge : ¬ momentumNorm (point χ) ≤ 2 * s := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hnχ
    rw [shellMultiplier_eq_zero_of_not_mem_annulus D j flavor (point χ) (by
      intro hmem; exact hlarge hmem.2), norm_zero]
  have hbound : v * ∑ χ, ‖shellMultiplier D j flavor (point χ)‖ ≤ V * K * C₀ * s := by
    rw [hsum]
    calc
      _ ≤ v * ∑ _χ ∈ S, C₀ / s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hm j flavor (point χ))) hv
      _ = v * S.card * (C₀ / s) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (V * K * s ^ 2) * (C₀ / s) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by field_simp
  obtain ⟨A, W, hi, hA, hW⟩ := shellCovariance_torus_image_gram D j flavor Γ τ hτ
  exact ⟨A, W, hi, fun x => (hA x).le.trans hbound, fun y => (hW y).le.trans hbound⟩

end TiltedIsing.Impl.RG
