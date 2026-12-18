-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Tactic

/-! # A uniform quadratic remainder at prescribed free zeros -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

private theorem imaginary_exp_remainder_le (t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ t ^ 2 := by
  have hnorm : ‖(t : ℂ) * Complex.I‖ = |t| := by simp [norm_mul]
  have h := Complex.norm_exp_sub_one_sub_id_le (by rw [hnorm]; exact ht)
  simpa [hnorm, sq_abs] using h

private theorem freeDispersion_remainder_identity (ρ : OpenDensitySimplex) (q : ℝ × ℝ) :
    freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) - freeLinearPart ρ q =
      (freeWeights ρ 1 : ℂ) * freeFermiPhase ρ 0 *
        (Complex.exp ((q.1 : ℂ) * Complex.I) - 1 - (q.1 : ℂ) * Complex.I) +
      (freeWeights ρ 2 : ℂ) * freeFermiPhase ρ 1 *
        (Complex.exp ((q.2 : ℂ) * Complex.I) - 1 - (q.2 : ℂ) * Complex.I) := by
  have hz := (freeDispersion_prescribed_zeros ρ).1
  have hbase : 1 + (freeWeights ρ 1 : ℂ) * freeFermiPhase ρ 0 +
      (freeWeights ρ 2 : ℂ) * freeFermiPhase ρ 1 = 0 := by
    simpa [freeDispersion, freeFermiPhase] using hz
  have he (a b : ℝ) : Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [freeDispersion, Prod.fst_add, Prod.snd_add, he]
  change 1 + (freeWeights ρ 1 : ℂ) *
      (freeFermiPhase ρ 0 * Complex.exp ((q.1 : ℂ) * Complex.I)) +
      (freeWeights ρ 2 : ℂ) *
      (freeFermiPhase ρ 1 * Complex.exp ((q.2 : ℂ) * Complex.I)) - _ = _
  simp only [freeLinearPart, Complex.ofReal_mul]
  linear_combination hbase

/-- The error after linearization is bounded by the sum of the weights times the squared
displacement, uniformly in the density (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeDispersion_quadratic_remainder (ρ : OpenDensitySimplex) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ 1) :
    ‖freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) - freeLinearPart ρ q‖ ≤
      (freeWeights ρ 1 + freeWeights ρ 2) * ‖q‖ ^ 2 := by
  have h₁ : |q.1| ≤ ‖q‖ := by simpa using norm_fst_le q
  have h₂ : |q.2| ≤ ‖q‖ := by simpa using norm_snd_le q
  have hs₁ : q.1 ^ 2 ≤ ‖q‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q.1) (norm_nonneg q)).2 h₁
  have hs₂ : q.2 ^ 2 ≤ ‖q‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q.2) (norm_nonneg q)).2 h₂
  have hphase (i : Fin 2) : ‖freeFermiPhase ρ i‖ = 1 := by
    unfold freeFermiPhase
    exact Complex.norm_exp_ofReal_mul_I _
  rw [freeDispersion_remainder_identity]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, hphase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (freeWeights_positive ρ 1),
    abs_of_pos (freeWeights_positive ρ 2)]
  have hb₁ := mul_le_mul_of_nonneg_left
    ((imaginary_exp_remainder_le q.1 (h₁.trans hq)).trans hs₁) (freeWeights_positive ρ 1).le
  have hb₂ := mul_le_mul_of_nonneg_left
    ((imaginary_exp_remainder_le q.2 (h₂.trans hq)).trans hs₂) (freeWeights_positive ρ 2).le
  nlinarith

/-- One Euclidean radius and lower-bound constant work at the positive-chirality zero for
every density in a compact set. -/
theorem freeDispersion_uniform_local_lower (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ ρ ∈ K, ∀ q : ℝ × ℝ,
      momentumNorm q < r →
        c * momentumNorm q ≤ ‖freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q)‖ := by
  obtain ⟨c, hc, hlin⟩ := freeLinearPart_uniform_lower K hK
  by_cases hne : K.Nonempty
  · have hcont := (continuous_freeWeights 1).add (continuous_freeWeights 2)
    obtain ⟨ρmax, hρmax, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    let B := freeWeights ρmax 1 + freeWeights ρmax 2
    have hB : 0 < B := add_pos (freeWeights_positive ρmax 1) (freeWeights_positive ρmax 2)
    refine ⟨min 1 (c / (2 * B)), c / (2 * Real.sqrt 2),
      lt_min zero_lt_one (by positivity), by positivity, ?_⟩
    intro ρ hρ q hq
    have hq' : ‖q‖ ≤ 1 :=
      (momentumProductNorm_le q).trans (le_of_lt (hq.trans_le (min_le_left _ _)))
    have hr := freeDispersion_quadratic_remainder ρ q hq'
    have hsum : freeWeights ρ 1 + freeWeights ρ 2 ≤ B := hmax hρ
    have hsmall : ‖q‖ ≤ c / (2 * B) :=
      (momentumProductNorm_le q).trans (le_of_lt (hq.trans_le (min_le_right _ _)))
    have hsmall' : 2 * B * ‖q‖ ≤ c := by
      simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hsmall
    have hquad : B * ‖q‖ ^ 2 ≤ (c / 2) * ‖q‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall' (norm_nonneg q)]
    have hr' : ‖freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) - freeLinearPart ρ q‖ ≤
        (c / 2) * ‖q‖ := hr.trans
      ((mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans hquad)
    have htri := norm_sub_le (freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q))
      (freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) - freeLinearPart ρ q)
    have hid : freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) -
        (freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q) - freeLinearPart ρ q) =
        freeLinearPart ρ q := by abel
    rw [hid] at htri
    have hhalf : (c / 2) * ‖q‖ ≤
        ‖freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q)‖ := by
      have hl := hlin ρ hρ q
      linarith
    have heu := momentumNorm_le_sqrt_two_mul_productNorm q
    have hsqrt : 0 < Real.sqrt 2 := by positivity
    calc
      c / (2 * Real.sqrt 2) * momentumNorm q ≤ (c / 2) * ‖q‖ := by
        have h := mul_le_mul_of_nonneg_left heu (show 0 ≤ c / (2 * Real.sqrt 2) by positivity)
        convert h using 1 <;> field_simp <;> ring
      _ ≤ _ := hhalf
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun ρ hρ => False.elim (hne ⟨ρ, hρ⟩)⟩

end TiltedIsing.Impl.Transfer
