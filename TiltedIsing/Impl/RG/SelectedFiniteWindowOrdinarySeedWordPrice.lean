-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedPrefix
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # Converting the calibrated seed price to the grouped cut units -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A common degree-weighted seed price becomes a common price on the
ordinary words consumed by the grouped cut expansion. Its activity is
bounded by twice the original summed price. -/
theorem finiteWindowOrdinarySeed_wordPrice_of_engineeringPrice
    (ρ : ℝ) (hρ : 0 < ρ) (M : SectorWord 0 → ℝ≥0∞) (hM : (∑' q, M q) < ⊤) :
    ∃ E : PlaneInputIndex → ℝ≥0∞,
      (∀ p, E p < ⊤) ∧ (∑' p, 2 * envelopeActivity ρ 1 0 E p) ≤ 2 * ∑' q, M q ∧
      ∀ (T κ : ℝ) [Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * T)] (v : ∀ q : SectorWord 0, VM q.1 0),
        (∀ q, ENNReal.ofReal (ρ^q.1) *
          (∫⁻ x, referenceUV_torusSteinerWeight (((2 : ℝ)^(0 : ℕ))⁻¹ * T) κ x
            ∂(v q).variation) ≤ M q) →
        ∀ p, torusReceivingWordMass T κ 0 (finiteWindowOrdinaryAsPlaneWords v) p ≤ E p := by
  classical
  let W (f : ℕ) := ENNReal.ofReal (ρ^f)
  have hW (f : ℕ) : W f ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne'
  have hWF (f : ℕ) : W f ≠ ⊤ := ENNReal.ofReal_ne_top
  let E : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,m⟩ => match m with
    | ⟨0,β,χ⟩ => (W f)⁻¹ * M ⟨f,β,χ⟩
    | ⟨_+1,_,_⟩ => 0
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | zero =>
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (hW f)).lt_top
        ((ENNReal.le_tsum ⟨f,β,χ⟩).trans_lt hM)
    | succ _ => exact ENNReal.zero_lt_top
  · rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    simp_rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro f
    rw [tsum_eq_zero_add' ENNReal.summable]
    have hPos (m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
        envelopeActivity ρ 1 0 E ⟨f,m+1,z⟩ = 0 := by
      simp only [envelopeActivity, E, mul_zero, ite_self]
    simp only [hPos, tsum_zero, add_zero]
    apply ENNReal.tsum_le_tsum
    rintro ⟨β,χ⟩
    by_cases hf : Even f ∧ 0 < f
    · have hGood : Even f ∧ 0 < f ∧ 0 ≤ 2 := ⟨hf.1,hf.2,Nat.zero_le _⟩
      simp only [envelopeActivity, E, W, ite_eq_left hGood, pow_zero, inv_one, Real.sqrt_one,
        one_pow, mul_one, div_one, Nat.factorial_zero, Nat.cast_one]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (hW f) (hWF f), one_mul]
    · simp [envelopeActivity, hf]
  · intro T κ _ v hPrice p
    rcases p with ⟨f,m,β,χ⟩
    cases m with
    | zero =>
      have hMass : torusReceivingWordMass T κ 0 (finiteWindowOrdinaryAsPlaneWords v)
          ⟨f,0,β,χ⟩ ≤ (W f)⁻¹ * M ⟨f,β,χ⟩ := by
        have h := mul_le_mul' (le_refl ((W f)⁻¹)) (hPrice ⟨f,β,χ⟩)
        simp only [W, ← mul_assoc, ENNReal.inv_mul_cancel (hW f) (hWF f), one_mul] at h
        simpa only [torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords, pow_zero, inv_one,
          one_smul] using h
      exact hMass
    | succ m =>
      simp only [torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords, E,
        VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
