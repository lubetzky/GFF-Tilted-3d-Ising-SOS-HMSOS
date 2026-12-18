-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeQuarticLocalization
import Mathlib.Tactic

/-! # Bare quartic localization on the actual signed kernel

Only the size-two contours can contribute. Their common activity
factors out before any limit in the finite regulator. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

private theorem kernel_add (n : ℕ) (V W : Alg (pairCount n))
    {k : ℕ} (w : Fin k → Leg) :
    phaseStrippedKernel n (V + W) w =
      phaseStrippedKernel n V w + phaseStrippedKernel n W w := by
  unfold phaseStrippedKernel
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp [map_add, add_mul]

private theorem kernel_smul (n : ℕ) (c : ℂ) (V : Alg (pairCount n))
    {k : ℕ} (w : Fin k → Leg) :
    phaseStrippedKernel n (c • V) w = c * phaseStrippedKernel n V w := by
  unfold phaseStrippedKernel
  have h (S : Finset (Fin (4 * pairCount n))) :
      (if hS : S.card = k then (TwoBlock.basis (pairCount n)).coord S (c • V) *
        (orderingMatrix n w S hS).det else 0) =
      c * (if hS : S.card = k then (TwoBlock.basis (pairCount n)).coord S V *
        (orderingMatrix n w S hS).det else 0) := by
    split_ifs <;> simp [map_smul, smul_eq_mul, mul_assoc]
  simp_rw [h, ← Finset.mul_sum]
  ring

theorem ell_add (n : ℕ) (V W : Alg (pairCount n)) : ell n (V + W) = ell n V + ell n W := by
  simp only [ell, quarticPermutationTerm, kernel_add, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem ell_smul (n : ℕ) (c : ℂ) (V : Alg (pairCount n)) : ell n (c • V) = c * ell n V := by
  simp_rw [ell, quarticPermutationTerm, kernel_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x₂ _
  apply Finset.sum_congr rfl
  intro x₃ _
  apply Finset.sum_congr rfl
  intro x₄ _
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- The actual bare signed kernel (6.33) is exactly linear in the
quartic coordinate, at each finite side. The higher contours carry no
quartic term before the first contraction. -/
theorem ell_bare_eq_mul (n : ℕ) (v : ℝ) :
    ell n (barePotential n v) = (v : ℂ) * ell n (barePotential n 1) := by
  rw [barePotential, barePotential, ell_add, ell_add,
    ell_bareHigher, ell_bareHigher, add_zero, add_zero, ell_smul, ell_smul]
  unfold plaquetteActivity
  norm_num
  ring

end TiltedIsing.Impl.Reference.GMT17Native
