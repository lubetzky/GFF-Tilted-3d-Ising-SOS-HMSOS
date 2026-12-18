-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Outgoing divisor on the chronological bilinear switches -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem bilinearDivisor_inverse_near_unit {z : ℂ} (hz : ‖z‖ ≤ 1 / 96) :
    (1 + z) ≠ 0 ∧ ‖(1 + z)⁻¹‖ ≤ 96 / 95 := by
  have h := norm_sub_norm_le (1 : ℂ) (1 + z)
  rw [norm_one, norm_sub_rev, add_sub_cancel_left] at h
  have hp : 0 < ‖(1 + z : ℂ)‖ := by linarith
  exact ⟨norm_pos_iff.mp hp, jetCarry_inverse_norm_le _ (by rwa [add_sub_cancel_left])⟩

/-- The reciprocal in a bilinear row is uniformly bounded. Its change is
supported on the switch at the output shell, where it is charged to that
shell's primitive budget. -/
theorem bilinearDivisor_le_of_admissible {D : KernelChart}
    (P Q : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hP : P.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κ b ρ c₁ cΓ M η aIn a J)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (j : ℕ) (hj : j ≤ J) (i : Option (Fin (j + 1))) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let old := i.elim X (fun k => X.replaceBefore Y k.val)
    let new := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    ‖(1 + new.outgoing j)⁻¹‖ ≤ 96 / 95 ∧
      ‖(1 + new.outgoing j)⁻¹ - (1 + old.outgoing j)⁻¹‖ ≤
        i.elim 0 (fun k => if k.val = j then (96 / 95 : ℝ) ^ 2 * a j else 0) := by
  have hp := bilinearDivisor_inverse_near_unit ((hP.2.2.2.2.2.2 j hj).2.2.1.trans hsmall)
  have hq := bilinearDivisor_inverse_near_unit ((hQ.2.2.2.2.2.2 j hj).2.2.1.trans hsmall)
  have hd : ‖Q.outgoing j - P.outgoing j‖ ≤ a j := by
    rw [norm_sub_rev]
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (hPQ.2.2.2 j hj).2.1
  have hc : ‖(1 + Q.outgoing j)⁻¹ - (1 + P.outgoing j)⁻¹‖ ≤
      (96 / 95 : ℝ) ^ 2 * a j := by
    rw [inv_sub_inv' hq.1 hp.1, norm_mul, norm_mul, add_sub_add_left_eq_sub, norm_sub_rev]
    calc
      _ ≤ (96 / 95 : ℝ) * a j * (96 / 95) :=
        mul_le_mul (mul_le_mul hq.2 hd (norm_nonneg _) (by norm_num)) hp.2
          (norm_nonneg _) (mul_nonneg (by norm_num) ((hPQ.2.2.2 j hj).1))
      _ = _ := by ring
  cases i with
  | none =>
      simpa [Item5PrimitivePrefix.replaceBefore, toPrimitive] using hp.2
  | some k =>
      have hk : k.val ≤ j := Nat.le_of_lt_succ k.isLt
      have h₁ : ¬ j < k.val := not_lt_of_ge hk
      by_cases h : k.val = j
      · have h₂ : j < k.val + 1 := by omega
        simpa [Item5PrimitivePrefix.replaceBefore, toPrimitive, h, h₁, h₂] using
          And.intro hq.2 hc
      · have h₂ : ¬ j ≤ k.val := by omega
        simpa [Item5PrimitivePrefix.replaceBefore, toPrimitive, h, h₁, h₂] using hp.2

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
