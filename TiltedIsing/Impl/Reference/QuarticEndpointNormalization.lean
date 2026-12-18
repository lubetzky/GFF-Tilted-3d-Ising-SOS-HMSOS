-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
import all TiltedIsing.Impl.Reference.C3QuarticTerminalNormalization
import Mathlib.Tactic

/-! # Outgoing field normalization in the quartic endpoint difference -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Compare the actual normalized readout to the pure readout at its own
outgoing scalar. The signed comparisons of the preceding shell may use
the actual outgoing divisor for both tracks. -/
theorem packet7C3Restart_prescribedDefect_le_of_commonDivisorReadout
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) {B F M : ℝ}
    (hM : 0 ≤ M) :
    let q : Fin (j+1) → ℂ := fun k => l k
    let r : Fin (j+1) → ℂ := fun k => z k
    let S := criticalComplexPrefixScalar D j (q, r)
    let Q := criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix q)
      (criticalExtendComplexPrefix r) j
    ‖z (j+1)‖ ≤ 1/2 → ‖S‖ ≤ 1/2 →
    ‖z (j+1) - S‖ ≤ F →
    ‖Q / (1 + z (j+1))^2‖ ≤ M →
    ‖l (j+1) - Q / (1 + z (j+1))^2‖ ≤ B →
    ‖(l (j+1) - l j) - coefficientRgPrescribedReferencePrefixBeta D j (q, r)‖ ≤
      B + 12 * M * F := by
  intro q r S Q hz hS hScalar hPure hDifference
  have hF : 0 ≤ F := (norm_nonneg _).trans hScalar
  let a := 1 + z (j+1)
  let b := 1 + S
  have hβ : coefficientRgPrescribedReferencePrefixBeta D j (q, r) =
      Q / b^2 - l j := by
    unfold coefficientRgPrescribedReferencePrefixBeta criticalComplexPrescribedReferenceBeta
    rw [show criticalExtendComplexPrefix q j = l j from
      dite_eq_left (Nat.lt_succ_self j)]
    rfl
  obtain ⟨haLower, haUpper⟩ := norm_add_one_bounds hz
  obtain ⟨hbLower, hbUpper⟩ := norm_add_one_bounds hS
  have ha : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) haLower)
  have hb : b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hbLower)
  have hSum : ‖b + a‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
  have hDen : (1/4 : ℝ) ≤ ‖b‖^2 := by
    change (1/4 : ℝ) ≤ ‖1 + S‖^2
    nlinarith [sq_nonneg (‖1 + S‖ - 1/2)]
  have hRatio : ‖(b^2 - a^2) / b^2‖ ≤ 12 * F := by
    rw [show b^2 - a^2 = -(z (j+1) - S) * (b+a) by dsimp only [a, b]; ring,
      norm_div, norm_mul, norm_neg, norm_pow]
    calc
      _ ≤ (F * 3) / ‖b‖^2 := div_le_div_of_nonneg_right
        (mul_le_mul hScalar hSum (norm_nonneg _) ((norm_nonneg _).trans hScalar)) (by positivity)
      _ ≤ (F * 3) / (1/4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
      _ = _ := by ring
  rw [hβ, show (l (j+1) - l j) - (Q / b^2 - l j) =
      (l (j+1) - Q / a^2) + (Q / a^2) * ((b^2 - a^2) / b^2) by field_simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show 12 * M * F = M * (12 * F) by ring]
  exact add_le_add hDifference (mul_le_mul hPure hRatio (norm_nonneg _) hM)

end TiltedIsing.Impl.Reference
