-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Complete-degree reserve for the omitted planar shell terms -/

public section

namespace TiltedIsing.Impl.RG

/-- Scaling the two output costs charges one power for every incoming field,
whether retained or contracted. The tree and selection counts are unchanged. -/
theorem jetKernelOneStepCountedBranching_scale_costs {n : ℕ} (f : Fin n → ℕ)
    (t A B Λ : ℝ) :
    jetKernelOneStepCountedBranching f (t * A) (t * B) Λ =
      t ^ (∑ i, f i) * jetKernelOneStepCountedBranching f A B Λ := by
  classical
  unfold jetKernelOneStepCountedBranching
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hprod :
      (∏ i, ((f i).choose (e i) : ℝ) * (t * A) ^ (e i) * (t * B) ^ (f i - e i)) =
        t ^ (∑ i, f i) *
          ∏ i, ((f i).choose (e i) : ℝ) * A ^ (e i) * B ^ (f i - e i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := (Fintype.mem_piFinset.mp he) i
    have hle : e i ≤ f i := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    have hpow : t ^ f i = t ^ e i * t ^ (f i - e i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, mul_pow, mul_pow]
    ring
  rw [hprod]
  ac_rfl

end TiltedIsing.Impl.RG
