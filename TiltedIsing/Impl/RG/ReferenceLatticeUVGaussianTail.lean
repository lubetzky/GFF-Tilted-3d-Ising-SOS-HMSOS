-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianBudget
import Mathlib.Tactic

/-! # High-scale centered Gaussian budget -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- The centered Gaussian shell-pair budget above a given scale decays
geometrically, uniformly in the ultraviolet cutoff and compact shape family. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_high_scale_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ M N : ℕ, ∀ ω ν : Bool,
      (∑ n ∈ Finset.range (N+1), ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := by
  obtain ⟨C, hC, H⟩ := referenceLatticeTorusShellPair_centeredGaussian_scale_sum_bound χ K hK hdet
  refine ⟨2*C, by positivity, ?_⟩
  intro B hBK t ht hB M N ω ν
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), ENNReal.ofReal
        (C * ((1 / (2 : ℝ)) ^ (n+M))) := by
      apply Finset.sum_le_sum
      intro n hn
      refine (H B hBK t ht hB (n+M) ω ν).trans ?_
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

/-- The high-scale budget remains uniform after summing both chiralities
of both shell factors. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_chirality_high_scale_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ M N : ℕ,
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := by
  obtain ⟨C, hC, H⟩ := referenceLatticeTorusShellPair_centeredGaussian_high_scale_bound χ K hK hdet
  refine ⟨4*C, by positivity, ?_⟩
  intro B hBK t ht hB M N
  calc
    _ ≤ ∑ _ω : Bool, ∑ _ν : Bool, ENNReal.ofReal (C * (1 / (2 : ℝ))^M) := by
      apply Finset.sum_le_sum
      intro ω hω
      apply Finset.sum_le_sum
      intro ν hν
      exact H B hBK t ht hB M N ω ν
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end TiltedIsing.Impl.RG
