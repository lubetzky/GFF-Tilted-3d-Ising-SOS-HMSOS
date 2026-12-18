-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.Elementary

/-! # Summing the finite-volume and bulk-tail vacuum errors -/

public section

namespace TiltedIsing.Impl.Transfer

/-- Statement for the numerical vacuum estimate of the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
The shells are `s₀ * dyadicScale j`, the volume is bounded by `H * N^2`,
and the stopping radius satisfies `N * s_J ≤ A`. The partial sum is the
finite-volume error before the stopping scale. The second sum is the bulk
tail from that scale. Their total, multiplied by the volume, is bounded
by a constant times the small parameter `δ`. -/
theorem witnessLastMode_vacuumError_sum_le (H A c : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C > 0, ∀ (N V s₀ δ : ℝ), 0 < N → 0 ≤ V → V ≤ H * N^2 → 0 < s₀ → 0 ≤ δ →
      ∀ J : ℕ, N * (s₀ * dyadicScale J) ≤ A →
        V * ((∑ j ∈ Finset.range J,
          δ * (s₀ * dyadicScale j)^2 * Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j)))) +
          ∑' l : ℕ, δ * (s₀ * dyadicScale (J+l))^2) ≤ C * δ := by
  obtain ⟨B, hB⟩ := eq_dyadic_source_sum 2 c (by norm_num) hc
  let K := max 0 B
  have hK : 0 ≤ K := le_max_left _ _
  refine ⟨H * (K + (4/3) * A^2) + 1, by positivity, ?_⟩
  intro N V s₀ δ hN hV hvol hs₀ hδ J hstop
  let r : ℝ := 1/4
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hrExp : r = Real.exp (-(2 * Real.log 2)) := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num [r]
  have hpow (j : ℕ) : dyadicScale j ^ 2 = r ^ j := by
    rw [hrExp, dyadicScale, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hterm (j : ℕ) : dyadicSourceTerm 2 c (N*s₀) j =
      dyadicScale j ^ 2 * Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j))) := by
    unfold dyadicSourceTerm dyadicWeight
    rw [show dyadicScale j ^ 2 = Real.exp (-((2 * (j : ℝ)) * Real.log 2)) by
      unfold dyadicScale
      rw [← Real.exp_nat_mul]
      congr 1
      ring]
    rw [show dyadicScale j * (N * s₀) = N * (s₀ * dyadicScale j) by ring]
  have hpos (j : ℕ) : 0 ≤ dyadicSourceTerm 2 c (N * s₀) j := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  have hsum : Summable (dyadicSourceTerm 2 c (N*s₀)) := by
    refine (summable_geometric_of_lt_one hr₀ hr₁).of_nonneg_of_le hpos fun j => ?_
    rw [hterm, hpow]
    exact mul_le_of_le_one_right (pow_nonneg hr₀ _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)))
  have hf : (∑ j ∈ Finset.range J, dyadicSourceTerm 2 c (N*s₀) j) ≤
      K * (1+N*s₀)⁻¹ ^ 2 := by
    have h := hB (N*s₀) (mul_nonneg hN.le hs₀.le)
    rw [polyDecay_eq_rpow _ _ (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_two] at h
    calc
      _ ≤ ∑' j, dyadicSourceTerm 2 c (N*s₀) j :=
        hsum.sum_le_tsum _ (fun j _ => hpos j)
      _ ≤ B * (1+N*s₀)⁻¹ ^ 2 := by simpa only [inv_pow] using h
      _ ≤ K * (1+N*s₀)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hhead :
      V * (∑ j ∈ Finset.range J,
        δ * (s₀ * dyadicScale j)^2 * Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j)))) ≤
      H*K*δ := by
    have he (j : ℕ) : δ * (s₀ * dyadicScale j)^2 *
        Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j))) =
        (δ * s₀^2) * dyadicSourceTerm 2 c (N*s₀) j := by rw [hterm]; ring
    simp_rw [he, ← Finset.mul_sum]
    have hratio : (N * s₀) * (1 + N * s₀)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    calc
      _ ≤ (H*N^2) * ((δ*s₀^2) * (K*(1+N*s₀)⁻¹^2)) :=
        mul_le_mul hvol (mul_le_mul_of_nonneg_left hf (by positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hpos j)) (by positivity)
      _ = H*K*δ * ((N*s₀)*(1+N*s₀)⁻¹)^2 := by ring
      _ ≤ H*K*δ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hratio)
  have htail : V * (∑' l : ℕ, δ * (s₀ * dyadicScale (J+l))^2) ≤
      H * ((4/3) * A^2) * δ := by
    have he (l : ℕ) : δ * (s₀ * dyadicScale (J+l))^2 =
        (δ * (s₀ * dyadicScale J)^2) * r^l := by
      rw [mul_pow, hpow, pow_add, mul_pow, hpow]
      ring
    simp_rw [he, tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    have hr : (1-r)⁻¹ = (4/3 : ℝ) := by norm_num [r]
    rw [hr]
    calc
      _ ≤ (H*N^2) * ((δ * (s₀ * dyadicScale J)^2) * (4/3)) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = (H*(4/3)*δ) * (N*(s₀*dyadicScale J))^2 := by ring
      _ ≤ (H*(4/3)*δ) * A^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold dyadicScale; positivity) hstop 2)
          (by positivity)
      _ = _ := by ring
  rw [mul_add]
  calc
    _ ≤ H * K * δ + H * ((4/3) * A^2) * δ := add_le_add hhead htail
    _ = H * (K + (4/3) * A^2) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ

end TiltedIsing.Impl.Transfer
