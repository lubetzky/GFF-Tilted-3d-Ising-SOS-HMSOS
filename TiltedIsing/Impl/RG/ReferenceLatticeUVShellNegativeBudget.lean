-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianUniform
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPairSymmetry
import Mathlib.Tactic

/-! # Centered Gaussian budget for negative lower shells -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Negative lower shells have a geometrically summable centered mass,
uniformly in the infrared cutoff and compact family of shapes. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_negative_scale_sum_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ n m : ℕ, ∀ ω ν : Bool,
      (∑ j ∈ Finset.range m,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) n (-(j : ℤ) - 1) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * ((2 : ℝ)^n)⁻¹ ^ 2) := by
  obtain ⟨C, hC, H⟩ := referenceLatticeTorusShellPair_centeredGaussian_compact_uniform χ K hK hdet
  refine ⟨2*C, by positivity, ?_⟩
  intro B hBK t ht hB n m ω ν
  have hs : (∑ j ∈ Finset.range m, (1 / (2 : ℝ)) ^ j) ≤ 2 := sum_geometric_two_le _
  calc
    _ ≤ ∑ j ∈ Finset.range m, ENNReal.ofReal
        (C * (2 : ℝ)^(-(j : ℤ)-1) * (2 : ℝ)^(-(3 * (n : ℤ)))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact H B hBK t ht hB n n (-(j : ℤ)-1) (by omega) ω ν
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m,
        C * (2 : ℝ)^(-(j : ℤ)-1) * (2 : ℝ)^(-(3 * (n : ℤ)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hj (j : ℕ) : (2 : ℝ)^(-(j : ℤ)-1) ≤ (1 / (2 : ℝ))^j := by
        rw [show -(j : ℤ)-1 = -(j : ℤ) + (-1) by omega, zpow_add₀ (by norm_num)]
        simp only [zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]
        have hp : 0 ≤ ((2 : ℝ)⁻¹)^j := by positivity
        norm_num at *
      have hh : (∑ j ∈ Finset.range m, (2 : ℝ)^(-(j : ℤ)-1)) ≤ 2 :=
        (Finset.sum_le_sum fun j _ => hj j).trans hs
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
        (show 0 ≤ (2 : ℝ)^(-(3 * (n : ℤ))) by positivity)
      refine hb.trans ?_
      simp only [zpow_neg, zpow_mul, zpow_ofNat, zpow_natCast, inv_pow]
      rw [← pow_mul, show 3 * n = n * 3 by omega, pow_mul, ← inv_pow, ← inv_pow]
      have hn : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      have hi : 0 ≤ ((2 : ℝ)^n)⁻¹ := by positivity
      have hi1 : ((2 : ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
      have hp : ((2 : ℝ)^n)⁻¹ ^ 3 ≤ ((2 : ℝ)^n)⁻¹ ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg (((2 : ℝ)^n)⁻¹)) (sub_nonneg.mpr hi1)]
      convert mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*C by positivity) using 1 <;> simp only [inv_pow] <;> ring

/-- The combined contribution of negative lower shells above a high
ultraviolet scale tends to zero uniformly in the infrared cutoff. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_negative_high_scale_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ M N m : ℕ, ∀ ω ν : Bool,
      (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range m,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) (-(j : ℤ)-1) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := by
  obtain ⟨C, hC, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_negative_scale_sum_bound χ K hK hdet
  refine ⟨2*C, by positivity, ?_⟩
  intro B hBK t ht hB M N m ω ν
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), ENNReal.ofReal
        (C * ((1 / (2 : ℝ)) ^ (n+M))) := by
      apply Finset.sum_le_sum
      intro n hn
      refine (H B hBK t ht hB (n+M) m ω ν).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have h : 0 ≤ ((2 : ℝ)^(n+M))⁻¹ := by positivity
      have hle : ((2 : ℝ)^(n+M))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hs : ((2 : ℝ)^(n+M))⁻¹ ^ 2 ≤ ((2 : ℝ)^(n+M))⁻¹ := by nlinarith
      calc
        _ ≤ C * ((2 : ℝ)^(n+M))⁻¹ := mul_le_mul_of_nonneg_left hs hC.le
        _ = _ := by rw [one_div, inv_pow]
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (N+1),
        C * ((1 / (2 : ℝ)) ^ (n+M))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro n hn
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_add]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hs : (∑ n ∈ Finset.range (N+1), (1 / (2 : ℝ))^n) ≤ 2 :=
        sum_geometric_two_le _
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
        (show 0 ≤ (1 / (2 : ℝ))^M by positivity)
      nlinarith

/-- Both orderings of negative lower shells have a uniformly small
high-scale tail, independently of the infrared cutoff. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_negative_twoSided_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N m : ℕ, ∀ ω ν : Bool,
      (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range m,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) (-(j : ℤ)-1) ω ν
              (QuotientAddGroup.mk x)‖ₑ) +
      (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range m,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (-(j : ℤ)-1) (n+M) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_negative_high_scale_bound χ K hK hdet
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < 2*C by positivity))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨M₀, ?_⟩
  intro M hM B hBK t ht hB N m ω ν
  have hs : (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range m,
      ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticeCenteredGaussianWeight (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) (-(j : ℤ)-1) (n+M) ω ν
            (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := by
    simpa only [referenceLatticeTorusShellPair_swap χ (t • B) _ _ ω ν] using
      H B hBK t ht hB M N m ν ω
  have hp : (1 / 2 : ℝ)^M ≤ (1 / 2 : ℝ)^M₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
  have hc : (2*C) * (1 / 2 : ℝ)^M₀ < ε := by
    simpa [mul_comm] using (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hM₀
  calc
    _ ≤ ENNReal.ofReal (C * (1 / (2 : ℝ))^M) +
        ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := add_le_add (H B hBK t ht hB M N m ω ν) hs
    _ = ENNReal.ofReal ((2*C) * (1 / (2 : ℝ))^M) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hc.le)

end TiltedIsing.Impl.RG
