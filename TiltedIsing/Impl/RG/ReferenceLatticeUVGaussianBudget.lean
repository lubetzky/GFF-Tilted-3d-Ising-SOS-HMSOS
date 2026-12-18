-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianUniform
import Mathlib.Tactic

/-! # Summed centered Gaussian shell-pair bound -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- The sum over lower nonnegative scales of centered Gaussian shell-pair
masses decays quadratically in the upper scale, uniformly in compact shapes. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_scale_sum_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ n : ℕ, ∀ ω ν : Bool,
      (∑ j ∈ Finset.range (n+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) n j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * ((2 : ℝ)^n)⁻¹ ^ 2) := by
  obtain ⟨C, hC, H⟩ := referenceLatticeTorusShellPair_centeredGaussian_compact_uniform χ K hK hdet
  refine ⟨2*C, by positivity, ?_⟩
  intro B hBK t ht hB n ω ν
  have hsum : ∑ j ∈ Finset.range (n+1), (2 : ℝ)^j ≤ 2 * 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ENNReal.ofReal
        (C * (2 : ℝ)^(j : ℤ) * (2 : ℝ)^(-(3 * (n : ℤ)))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact H B hBK t ht hB n n j (by exact_mod_cast hjn) ω ν
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (n+1),
        C * (2 : ℝ)^(j : ℤ) * (2 : ℝ)^(-(3 * (n : ℤ)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro j hj
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [zpow_natCast, zpow_neg, zpow_mul]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hp : 0 < (2 : ℝ)^n := by positivity
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC.le)
        (by positivity : 0 ≤ ((2 : ℝ) ^ (3 : ℤ))⁻¹ ^ n)
      simp only [zpow_ofNat] at hh
      have hh' : (C * ∑ j ∈ Finset.range (n+1), (2 : ℝ)^j) *
          (((2 : ℝ)^3)^n)⁻¹ ≤ (C * (2 * 2^n)) * (((2 : ℝ)^3)^n)⁻¹ := by
        simpa only [inv_pow] using hh
      refine hh'.trans_eq ?_
      rw [← pow_mul]
      have he : (2 : ℝ) ^ (3 * n) = ((2 : ℝ)^n)^3 := by rw [mul_comm 3 n, pow_mul]
      rw [he]
      field_simp

/-- The centered Gaussian shell-pair masses have a cutoff-independent
budget after summation over both nonnegative shell scales. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_double_sum_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ ω ν : Bool,
      (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range (n+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) n j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, H⟩ := referenceLatticeTorusShellPair_centeredGaussian_scale_sum_bound χ K hK hdet
  refine ⟨2*C, by positivity, ?_⟩
  intro B hBK t ht hB N ω ν
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), ENNReal.ofReal (C * ((2 : ℝ)^n)⁻¹ ^ 2) :=
      Finset.sum_le_sum (fun n _ => H B hBK t ht hB n ω ν)
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (N+1), C * ((2 : ℝ)^n)⁻¹ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro n hn
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      have hs : (∑ n ∈ Finset.range (N+1), ((2 : ℝ)^n)⁻¹ ^ 2) ≤ 2 := by
        calc
          _ ≤ ∑ n ∈ Finset.range (N+1), (1 / (2 : ℝ)) ^ n := by
            apply Finset.sum_le_sum
            intro n hn
            have h : 0 ≤ ((2 : ℝ)^n)⁻¹ := by positivity
            have hle : ((2 : ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            calc
              _ ≤ ((2 : ℝ)^n)⁻¹ := by nlinarith
              _ = _ := by rw [one_div, inv_pow]
          _ ≤ 2 := sum_geometric_two_le _
      nlinarith

end TiltedIsing.Impl.RG
