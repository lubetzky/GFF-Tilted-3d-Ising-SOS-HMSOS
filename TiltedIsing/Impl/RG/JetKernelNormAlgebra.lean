-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # Triangle inequalities for the jet norm -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Finite/infinite norm sums commute in the extended nonnegative reals. -/
theorem jetNorm_tsum_sum {I Z : Type*} [Fintype I] (f : I → Z → ENNReal) :
    (∑' z, ∑ i, f i z) = ∑ i, ∑' z, f i z := by
  have hh := ENNReal.tsum_comm (f := fun z i => f i z)
  simpa only [tsum_fintype] using hh

/-- The sector norm satisfies the triangle inequality, including
infinite masses. -/
theorem JetKernel.add_sectorNorm_le {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    (K.add L).sectorNorm κ s n a ≤ K.sectorNorm κ s n a + L.sectorNorm κ s n a := by
  rw [(K.add L).sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at κ s n a 0,
    L.sectorNorm_eq_at κ s n a 0, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro z
  change ENNReal.ofReal (‖K.value (n + 1) a _ + L.value (n + 1) a _‖ * _) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((‖K.value (n + 1) a _‖ + ‖L.value (n + 1) a _‖) *
        (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le))
    _ ≤ _ := by rw [add_mul]; exact ENNReal.ofReal_add_le

/-- Degree normalization preserves the triangle inequality. -/
theorem JetKernel.add_degreeNorm_le {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (K.add L).degreeNorm κ s n ≤ K.degreeNorm κ s n + L.degreeNorm κ s n := by
  unfold degreeNorm
  rw [← mul_add, ← ENNReal.tsum_add]
  exact mul_le_mul_right (ENNReal.tsum_le_tsum (fun a => K.add_sectorNorm_le L κ s hs _ a)) _

/-- The full norm satisfies the triangle inequality with constant one. -/
theorem JetKernel.add_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (K.add L).normAt κ ρ s ≤ K.normAt κ ρ s + L.normAt κ ρ s := by
  unfold normAt
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_add]
  exact mul_le_mul_right (K.add_degreeNorm_le L κ s hs n) _

/-- Finite kernel sums satisfy the sector triangle inequality, with
the summation over relative positions justified in ENNReal. -/
theorem JetKernel.finSum_sectorNorm_le {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    (JetKernel.finSum K).sectorNorm κ s n a ≤ ∑ i, (K i).sectorNorm κ s n a := by
  rw [(JetKernel.finSum K).sectorNorm_eq_at κ s n a 0]
  simp_rw [(K _).sectorNorm_eq_at κ s n a 0]
  rw [← jetNorm_tsum_sum]
  apply ENNReal.tsum_le_tsum
  intro z
  change ENNReal.ofReal (‖∑ i, (K i).value (n + 1) a _‖ * _) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((∑ i, ‖(K i).value (n + 1) a _‖) *
        (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
        (mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le))
    _ = _ := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le)

/-- Finite sums satisfy the normalized degree triangle inequality. -/
theorem JetKernel.finSum_degreeNorm_le {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (JetKernel.finSum K).degreeNorm κ s n ≤ ∑ i, (K i).degreeNorm κ s n := by
  unfold degreeNorm
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  calc
    _ ≤ ∑' a : Fin (n + 2) → JetLeg, ∑ i, (K i).sectorNorm κ s (n + 1) a :=
      ENNReal.tsum_le_tsum (fun a => JetKernel.finSum_sectorNorm_le K κ s hs _ a)
    _ = _ := jetNorm_tsum_sum _

/-- The full norm of a finite kernel sum is bounded by the sum of norms. -/
theorem JetKernel.finSum_normAt_le {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (JetKernel.finSum K).normAt κ ρ s ≤ ∑ i, (K i).normAt κ ρ s := by
  unfold normAt
  rw [← jetNorm_tsum_sum]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (JetKernel.finSum_degreeNorm_le K κ s hs n) _

end TiltedIsing.Impl.RG
