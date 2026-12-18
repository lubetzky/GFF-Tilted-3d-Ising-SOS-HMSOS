-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- After reserving the ordinary activity, any finite collection of priced source degrees
fits in the remaining reserve by shrinking the source weight. -/
theorem packet9MarkedEnvelopeActivity_exists_small
    (m j : ℕ) (A : ℝ) (hA : 0 ≤ A) (M : PlaneInputIndex → ℝ≥0∞)
    (b : ℝ≥0∞)
    (hOrd : (∑' p, packet9MarkedEnvelopeActivity m A 0 j M p) < b)
    (hFull : (∑' p, packet9MarkedEnvelopeActivity m A 1 j M p) < ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∑' p, packet9MarkedEnvelopeActivity m A δ j M p) < b := by
  let E₀ := ∑' p, packet9MarkedEnvelopeActivity m A 0 j M p
  let E₁ := ∑' p, packet9MarkedEnvelopeActivity m A 1 j M p
  have hMajorant (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (p : PlaneInputIndex) :
      packet9MarkedEnvelopeActivity m A δ j M p ≤
        packet9MarkedEnvelopeActivity m A 0 j M p +
          ENNReal.ofReal δ * packet9MarkedEnvelopeActivity m A 1 j M p := by
    obtain ⟨f,l,β,c⟩ := p
    by_cases h : Even f ∧ 0 < f ∧ l ≤ m
    · cases l with
      | zero =>
        simp only [packet9MarkedEnvelopeActivity, h, ite_true, pow_zero]
        exact le_self_add
      | succ l =>
        let R := ((2 : ℝ)^j)⁻¹
        let F := (A * Real.sqrt R)^f *
          R^((∑ i, (selectedPlaneDirections (β i)).length) + (l+1)) / R^2
        have hF : 0 ≤ F := by dsimp only [F, R]; positivity
        have hPow : δ^(l+1) ≤ δ := by
          rw [pow_succ]
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hδ hδ₁) hδ).trans_eq (one_mul _)
        have hFact : 0 ≤ ((l+1).factorial : ℝ) := Nat.cast_nonneg _
        simp only [packet9MarkedEnvelopeActivity, h, and_self, ite_true, zero_pow (Nat.succ_ne_zero l),
          one_pow, mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul, zero_add]
        change ENNReal.ofReal (F * δ^(l+1) / (l+1).factorial) * M _ ≤
          ENNReal.ofReal δ * (ENNReal.ofReal (F * 1 / (l+1).factorial) * M _)
        rw [← mul_assoc, ← ENNReal.ofReal_mul hδ]
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one, ← mul_div_assoc, mul_comm δ F]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hF) hFact
    · simp only [packet9MarkedEnvelopeActivity, h, ite_false, mul_zero, add_zero, le_rfl]
  have hSum (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
      (∑' p, packet9MarkedEnvelopeActivity m A δ j M p) ≤ E₀ + ENNReal.ofReal δ * E₁ := by
    simpa only [E₀, E₁, ENNReal.tsum_add, ENNReal.tsum_mul_left] using
      ENNReal.tsum_le_tsum (hMajorant δ hδ hδ₁)
  have hE₀ : E₀ ≠ ⊤ := hOrd.ne_top
  by_cases hb : b = ⊤
  · exact ⟨1, zero_lt_one, le_rfl, hb ▸ hFull⟩
  let gap := b.toReal - E₀.toReal
  have hgap : 0 < gap := sub_pos.mpr ((ENNReal.toReal_lt_toReal hE₀ hb).mpr hOrd)
  let δ := min 1 (gap / (2 * (E₁.toReal + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hgap (by positivity))
  have hbnd : δ * E₁.toReal < gap := by
    have hδ' : δ ≤ gap / (2 * (E₁.toReal + 1)) := min_le_right _ _
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2 * (E₁.toReal + 1))).mp hδ'
    nlinarith [mul_nonneg hδ.le (ENNReal.toReal_nonneg (a := E₁))]
  refine ⟨δ, hδ, min_le_left _ _, (hSum δ hδ.le (min_le_left _ _)).trans_lt ?_⟩
  have hE₁ : E₁ ≠ ⊤ := hFull.ne
  rw [← ENNReal.ofReal_toReal hE₀, ← ENNReal.ofReal_toReal hE₁,
    ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_toReal hb]
  apply (ENNReal.ofReal_lt_ofReal_iff (hgap.trans_le (sub_le_self _ ENNReal.toReal_nonneg))).mpr
  linarith only [hbnd, show gap = b.toReal - E₀.toReal from rfl]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
