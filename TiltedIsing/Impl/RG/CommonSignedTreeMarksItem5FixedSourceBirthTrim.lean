-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
import Mathlib.Tactic

/-! # A primitive variation birth with a common source table -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- With a common source table at the switched shell, the carry
at a primitive birth is entirely charged to the change of the ratio.
The old-side cap, unary cap, and branch cap all use the original cutoff
and the same segment weight. This includes a common source inserted at
the variation birth shell. -/
theorem addressRemainderChange_fixedSourceBirth_env_of_wick (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (P Q : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
        (b τ : ℝ) (keep : List (Option ℕ) → Prop) {a : ℝ},
        0 < b → D.sampler.Valid D.shell (j + 1) →
        ‖(P.history j).2‖ ≤ 1 / 96 → ‖(Q.history j).2‖ ≤ 1 / 96 →
        ‖(Q.history j).2 - (P.history j).2‖ ≤ a →
        P.source j = Q.source j →
        let X := P.replaceBefore Q j
        let Y := P.replaceBefore Q (j + 1)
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
            (K * (ENNReal.ofReal (3 * a) * pred + (unary + branch))) := by
  obtain ⟨cap, hcap, trim⟩ := addressRemainderChange_canonicalTrim_env_of_valid D
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨K, hK, hK₁, trim⟩ := trim κ hκ hκcap
  refine ⟨K, hK, hK₁, ?_⟩
  intro P Q j m F b τ keep a hb hv hP hQ hδ hSource X Y s t T w pred unary branch hPred hU hB
  have hXH : X.history j = P.history j := by simp only [X, replaceBefore, lt_irrefl, ite_false]
  have hYH : Y.history j = Q.history j := by simp only [Y, replaceBefore, Nat.lt_succ_self, ite_true]
  have hXY : Y.source j = X.source j := by
    simp only [X, Y, replaceBefore, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hSource]
  obtain ⟨hX₀, hIX⟩ := Item5PrescribedExpansion.birth_inverse_bounds (X.history j).2 (by rw [hXH]; exact hP)
  obtain ⟨hY₀, hIY⟩ := Item5PrescribedExpansion.birth_inverse_bounds (Y.history j).2 (by rw [hYH]; exact hQ)
  have hΓ (e : CoefficientRgEdge) (v w : Fin 2) : ‖Y.source j e v w - X.source j e v w‖ ≤ 0 := by
    rw [hXY, sub_self, norm_zero]
  let carry := ENNReal.ofReal (3 * a) * pred
  have hCarry : Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t) carry := by
    refine (markedFieldCarry_birth_env_of_predecessor P Q j m
      F τ keep hb.le pred hX₀ hY₀ hIX hIY hΓ hPred).of_le (fun _ _ => le_rfl) ?_
    simp only [mul_zero, ENNReal.ofReal_zero, ite_self, add_zero]
    have hRatio : ‖(Y.history j).2 - (X.history j).2‖ ≤ a := by rwa [hYH, hXH]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))) _
  exact trim X Y j hv F m b τ keep hb (carry + (unary + branch))
    (X.markedTrimInput_env_of_arityEnvelopes_and_carry Y j m F w κ b carry unary branch hCarry hU hB)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
