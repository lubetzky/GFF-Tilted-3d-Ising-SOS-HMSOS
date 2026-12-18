-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthCarryAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimInduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import Mathlib.Tactic

/-! # Chronological shell birth through the marked sampler -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

private theorem birth_inverse_bounds (z : ℂ) (hz : ‖z‖ ≤ 1 / 96) :
    1 + z ≠ 0 ∧ ‖(1 + z)⁻¹‖ ≤ 4 / 3 := by
  have hl : (1 : ℝ) ≤ ‖1 + z‖ + ‖z‖ := by
    simpa only [add_sub_cancel_right, norm_one] using norm_sub_le (1 + z) z
  have hp : 0 < ‖1 + z‖ := by linarith
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
  linarith

/-- A primitive birth at shell `j` enters the canonical marked
remainder at shell `j+1`. The ratio carry receives the old-side
predecessor cap. The direct local carry is present only at singleton
order and only when the restriction admits its empty tag list. -/
theorem addressRemainderChange_birth_env_of_admissible_and_wick (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j ≤ J →
      D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop)
        {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ},
      0 < b → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      let X := P.toPrimitive.replaceBefore Q.toPrimitive j
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + 1)
      let T := D.item5PositiveAddressTransport
      let w := Item5AddressFamily.allSegmentsWeight D τ keep
      ∀ pred unary branch : ENNReal,
        Env (item5RelativeOccurrenceRow (X.addressRemainder j)
          (T.remainder X j m) F w κ b s s) pred →
        Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
          (T.wick X Y j true m) F w κ b s t) unary →
        Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
          (T.wick X Y j false m) F w κ b s t) branch →
        Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
          (T.marked X Y (j + 1) m) F w κ b t t)
          (K * ((ENNReal.ofReal (3 * a j) * pred +
            (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
              (3 * ENNReal.ofReal (b ^ 2 / 2 * (a j * (2 : ℝ) ^ (η * (j : ℝ))))) else 0)) +
            (unary + branch))) := by
  obtain ⟨κ₀, hκ₀, hTrim⟩ := Item5PrimitivePrefix.addressRemainderChange_canonicalTrim_env_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hTrim⟩ := hTrim κ hκ hκle
  refine ⟨K, hK, hK₁, ?_⟩
  intro P Q j J hj hv F m b τ keep κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn a
    hb hz hP hQ hDiff X Y s t T w pred unary branch hPred hUnary hBranch
  have hXH : X.history j = P.history j := by
    simp only [X, Item5PrimitivePrefix.replaceBefore, lt_irrefl, ite_false, toPrimitive]
  have hYH : Y.history j = Q.history j := by
    simp only [Y, Item5PrimitivePrefix.replaceBefore, Nat.lt_succ_self, ite_true, toPrimitive]
  have hXS : X.source j = P.source j := by
    simp only [X, Item5PrimitivePrefix.replaceBefore, lt_irrefl, ite_false, toPrimitive]
  have hYS : Y.source j = Q.source j := by
    simp only [Y, Item5PrimitivePrefix.replaceBefore, Nat.lt_succ_self, ite_true, toPrimitive]
  have hXz : ‖(X.history j).2‖ ≤ 1 / 96 := by
    rw [hXH]
    exact (hP.2.2.2.2.2.2 j hj).2.1.trans hz
  have hYz : ‖(Y.history j).2‖ ≤ 1 / 96 := by
    rw [hYH]
    exact (hQ.2.2.2.2.2.2 j hj).2.1.trans hz
  obtain ⟨hX₀, hIX⟩ := birth_inverse_bounds _ hXz
  obtain ⟨hY₀, hIY⟩ := birth_inverse_bounds _ hYz
  have hΓ (e : CoefficientRgEdge) (v w : Fin 2) :
      ‖Y.source j e v w - X.source j e v w‖ ≤ a j * (2 : ℝ) ^ (η * (j : ℝ)) := by
    rw [hXS, hYS, norm_sub_rev]
    exact (hDiff.2.2.2 j hj).2.2.1 e v w
  have hRatio : ‖(Y.history j).2 - (X.history j).2‖ ≤ a j := by
    rw [hXH, hYH, norm_sub_rev]
    linarith [(hDiff.2.2.2 j hj).2.1, norm_nonneg ((P.history j).1 - (Q.history j).1),
      norm_nonneg (P.outgoing j - Q.outgoing j)]
  let localCap := if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
    (3 * ENNReal.ofReal (b ^ 2 / 2 * (a j * (2 : ℝ) ^ (η * (j : ℝ))))) else 0
  let carry := ENNReal.ofReal (3 * a j) * pred + localCap
  have hCarry : Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t) carry := by
    refine (Item5PrimitivePrefix.markedFieldCarry_birth_env_of_predecessor P.toPrimitive Q.toPrimitive j m
      F τ keep hb.le pred hX₀ hY₀ hIX hIY hΓ hPred).of_le (fun _ _ => le_rfl) ?_
    have hr : ENNReal.ofReal (3 * ‖(Y.history j).2 - (X.history j).2‖) ≤
        ENNReal.ofReal (3 * a j) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))
    exact add_le_add (mul_le_mul_left hr pred) le_rfl
  exact hTrim X Y j hv F m b τ keep hb (carry + (unary + branch))
    (X.markedTrimInput_env_of_arityEnvelopes_and_carry Y j m F w κ b carry unary branch
      hCarry hUnary hBranch)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
