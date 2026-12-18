-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSplit

import Mathlib.Tactic

/-! # The direct divisor term of a fresh marked successor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The direct fresh divisor variation is paid by the unmarked
incoming cap times the chronological gain. The remaining term is the
actual Wick mass of the last switch. -/
theorem packet9_freshSuccessorMass_le_divisorBudget_add_wick
    {D : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion D)
    (hq : q ≠ 0) (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (J l : ℕ) {κWide b ρ c₁ cΓ M κ τ θ Q U : ℝ}
    (hQ : 0 ≤ Q)
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun i => Q * decay (1 / 32) ^ i) (J + l)) :
    let W := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let V := packet9RouteBSubwordWeight D.shell θ J q none * decay (1 / 4) ^ l
    let n := J + l
    packet9RouteBTailIncomingMass Y P A F κ b τ n (some (n + 1)) ≤ ENNReal.ofReal (W * U) →
    packet9RouteBSuccessorFreshMass Y P A F κ b τ n none ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * Q * U * V) +
        packet9RouteBChronologicalWickMass Y P A F κ b τ n (some (Fin.last n)) := by
  intro W V n hIn
  let gain := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hg : 0 ≤ gain := by unfold gain; positivity
  have hW : 0 ≤ W := by
    have hs : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold W packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (pow_nonneg (decay_pos _).le _)
  have hWV : gain * W = V := by
    unfold gain W V packet9RouteBSubwordWeight
    simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_false, ite_true, mul_one]
    ring
  have htime : decay (1 / 32) ^ n ≤ gain := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn : (J : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right J l
    linarith only [hn]
  have hz : ‖(1 + (Y.history n).2) - (1 + (P.history n).2)‖ ≤ Q * gain := by
    rw [show (1 + (Y.history n).2) - (1 + (P.history n).2) =
      (Y.history n).2 - (P.history n).2 by ring, norm_sub_rev]
    refine (le_trans ?_ (hD.2.2.2 n le_rfl).2.1).trans (mul_le_mul_of_nonneg_left htime hQ)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  simp only [packet9RouteBSuccessorFreshMass, hq, Option.isSome_none, Bool.false_eq_true, or_false, ite_false]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz (by norm_num))) hIn).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity [hQ, hg])]
  congr 1
  rw [← hWV]
  ring

end TiltedIsing.Impl.RG.Weak51
end
