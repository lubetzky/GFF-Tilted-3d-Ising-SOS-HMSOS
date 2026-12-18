-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitEnvelopeSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveLabels
import Mathlib.Tactic

/-! # A common majorant for the selected positively allocated child at birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- On a relative source slot the selected birth is bounded by a local
bilinear difference and the old remainder times the difference of
normalizers. The same majorant can be used at every restored anchor,
for any ambient Wick color, allocation, or arity. -/
theorem item5_relativeBirthMajorant_of_predecessor {D : KernelChart} {j o : ℕ}
    (H K : Hist j) (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (τ κ b s C : ℝ) (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let diff := ENNReal.ofReal (18 * ‖ξ - ζ‖)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let value (J : Hist j) G (S : Item5RemainderSlot) :=
      (Item5CenteredState.localState D).prepared J G S.word S.degree S.legs S.positions
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ e v w, ‖Δ e v w - Γ e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow A (pull o) F w κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ diff * cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ y p,
        let S := p.atAnchor y
        let n := p.1 + 2
        let N := ‖ζ⁻¹ ^ (n / 2)‖ₑ
        p.weight κ b s s y *
          ((if keep [] then ‖value K Δ S - value H Γ S‖ₑ else 0) +
            ‖ξ⁻¹ ^ (n / 2) - ζ⁻¹ ^ (n / 2)‖ₑ * (A S).cutoffMass F w) ≤
          (ENNReal.ofReal ((17 / 16 : ℝ) ^ n) * N) * B p := by
  intro ζ ξ diff w value hx hy hmax hΓ hpred
  obtain ⟨R, hR, hRsum⟩ := item5RelativeCutoffMass_env_of_occurrences A pull F w κ b s s hpred
  obtain ⟨L, hLs, hL, hLsum⟩ := item5_relativePreparedLocal_env_of_bilinear_support
    (D := D) H (fun e v w => Δ e v w - Γ e v w) o κ b s C hΓ
  let T (p : Item5RelativeSourceSlot o) := if keep [] then L p else 0
  let B (p : Item5RelativeSourceSlot o) := diff * R p + ‖ζ‖ₑ * T p
  refine ⟨B, ?_, ?_⟩
  · have hsum : (∑' p, T p) ≤ if o = 0 ∧ keep [] then
        (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0 := by
      by_cases hkeep : keep []
      · simpa only [T, hkeep, ite_true, and_true] using hLsum
      · simp [T, hkeep]
    unfold B
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul_right hRsum _) (mul_le_mul_right hsum _)
  intro y p S n N
  let a := ENNReal.ofReal ((17 / 16 : ℝ) ^ n)
  have hw : S.word ≠ [] := by
    have hl : S.word.length = o + 1 := List.length_ofFn
    intro he
    rw [he, List.length_nil] at hl
    exact Nat.succ_ne_zero o hl.symm
  have hdiff : value K Δ S - value H Γ S =
      value H (fun e v w => Δ e v w - Γ e v w) S :=
    Item5BranchPlacementLabel.prepared_sub_of_nonempty H K Γ Δ S hw
  have hlocal : p.weight κ b s s y *
      (if keep [] then ‖value K Δ S - value H Γ S‖ₑ else 0) ≤ T p := by
    rw [hdiff]
    by_cases hkeep : keep []
    · simpa only [T, hkeep, ite_true] using hL y p
    · simp [T, hkeep]
  have hratio : ‖ξ⁻¹ ^ (n / 2) - ζ⁻¹ ^ (n / 2)‖ₑ ≤ a * N * diff := by
    have hpower : (17 / 16 : ℝ) ^ (n / 2 + n / 2) ≤ (17 / 16 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold a N diff
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 18 * ‖ξ - ζ‖ * (17 / 16 : ℝ) ^ (n / 2 + n / 2) * ‖ζ⁻¹ ^ (n / 2)‖ :=
        item5_unaryRatio_power_le hx hy hmax _
      _ ≤ 18 * ‖ξ - ζ‖ * (17 / 16 : ℝ) ^ n * ‖ζ⁻¹ ^ (n / 2)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have hN : N * (‖ζ‖ₑ * T p) = T p := by
    rw [← mul_assoc]
    by_cases hp : p.1 = 0
    · have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hx)
      have hn : N = ‖ζ⁻¹‖ₑ := by simp [N, n, hp]
      rw [hn, ← enorm_mul, inv_mul_cancel₀ hζ, enorm_one, one_mul]
    · simp [T, hLs p hp]
  have ha : 1 ≤ a := ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
  rw [mul_add, mul_left_comm (p.weight κ b s s y)]
  calc
    _ ≤ T p + (a * N * diff) * R p := add_le_add hlocal (mul_le_mul' hratio (hR y p))
    _ ≤ a * T p + (a * N * diff) * R p :=
      add_le_add (le_mul_of_one_le_left' ha) le_rfl
    _ = (a * N) * B p := by
      unfold B
      rw [mul_add, mul_assoc a N (‖ζ‖ₑ * T p), hN]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
