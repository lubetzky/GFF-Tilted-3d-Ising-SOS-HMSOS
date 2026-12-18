-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopUnionMass
import all TiltedIsing.Impl.Reference.GMT17NativeTopUnionMass
import Mathlib.Tactic

/-! # Spatial truncation of the anchored top-shell tuple expansion

At fixed order the absolute tail from tuples of large diameter comes
with one inverse power of the diameter threshold. The sine readout
may still spend one first spatial moment.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped ENNReal

private theorem topTupleMass_mono (n : ℕ) (v : ℝ) (k : ℕ)
    (g : Fin (2 * (2 * pairCount n))) {p q : Finset (Fin (2 * (2 * pairCount n))) → ℝ≥0∞}
    (h : ∀ S, p S ≤ q S) :
    topTupleMass n v k g p ≤ topTupleMass n v k g q := by
  unfold topTupleMass
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ =>
    Finset.sum_le_sum fun _ _ => mul_le_mul' le_rfl (h (Finset.univ.biUnion τ)))

private theorem topTupleMass_mul (n : ℕ) (v : ℝ) (k : ℕ)
    (g : Fin (2 * (2 * pairCount n))) (a : ℝ≥0∞)
    (p : Finset (Fin (2 * (2 * pairCount n))) → ℝ≥0∞) :
    topTupleMass n v k g (fun U => p U * a) = topTupleMass n v k g p * a := by
  simp only [topTupleMass, mul_assoc, Finset.sum_mul]

private theorem nativeSupportMoment_tail_le (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (S : Finset (Fin (2 * (2 * pairCount n)))) :
    (if ENNReal.ofReal (1 + D) ≤ nativeSupportMoment n S then nativeSupportMoment n S else 0) ≤
      nativeSupportMoment n S ^ 2 * (ENNReal.ofReal (1 + D))⁻¹ := by
  split_ifs with h
  · have h₀ : ENNReal.ofReal (1 + D) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have htop : ENNReal.ofReal (1 + D) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      _ = (nativeSupportMoment n S * ENNReal.ofReal (1 + D)) * (ENNReal.ofReal (1 + D))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h₀ htop, mul_one]
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
  · exact zero_le

/-- The absolute omitted mass with a first moment and with at least
one pair of sites at distance at least `D` in the full vertex union. -/
theorem topTupleMass_spatialTail_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k g (D : ℝ), 0 ≤ D →
      topTupleMass n v k g (fun S =>
        if ENNReal.ofReal (1 + D) ≤ nativeSupportMoment n S then nativeSupportMoment n S else 0) ≤
        ENNReal.ofReal (B * |v| * (1 / 2 : ℝ) ^ k) * (ENNReal.ofReal (1 + D))⁻¹ := by
  obtain ⟨B, r, hB, hr, hmass⟩ := topTupleMass_square_bound
  refine ⟨B, r, hB, hr, fun n v hv k g D hD => ?_⟩
  refine (topTupleMass_mono n v k g (nativeSupportMoment_tail_le n D hD)).trans ?_
  rw [topTupleMass_mul]
  exact mul_le_mul' (hmass n v hv k g) le_rfl

end TiltedIsing.Impl.Reference.GMT17Native
