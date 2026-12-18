-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFourSourceCutoffSeries
import Mathlib.Tactic

/-! # The actual two-source cutoff bound from the four-source memory -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The order-zero cutoff term is bounded by the two-moment
difference of the free bubbles before the coupling recurrence. -/
theorem referenceUV_torusSmoothedScalarDifferenceOrderMass_zero_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (B : ℝ≥0∞)
    (hB : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
        ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
          referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤ B) :
    referenceUV_torusSmoothedScalarDifferenceOrderMass 0 L hL M h (n+p) n v hv κ ≤ 4*B := by
  unfold referenceUV_torusSmoothedScalarDifferenceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, B := Finset.sum_le_sum fun χ _ =>
      (referenceUV_torusSmoothedScalarCoefficient_free_difference_le L hL M h n p v hv hev κ χ
        (.inr 1)).trans (hB (χ 0))
    _ = _ := by simp [nsmul_eq_mul]

/-- The free bubble difference and the actual unsmoothed four-source
difference bound the signed smoothed two-source series. -/
theorem referenceUV_torusSmoothedScalarDifferenceSeries_le_of_fourSourceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (hn : h+(n : ℤ) ≤ M) (hp : h+((n+p : ℕ) : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T A A' : ℝ≥0∞)
    (hB : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
        referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤ B)
    (hT : (∑' r, γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h (n+p) n v κ) ≤ T)
    (hA : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ A)
    (hA' : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h (n+p) v hv κ) ≤ A')
    (hsmall : γ*64*(A+A') ≤ 1/2) :
    let V := ∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(volume.withDensityᵥ v).variation
    (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h (n+p) n v hv κ) ≤
      2*(4*B+γ*(576*ENNReal.ofReal C*V*T)) := by
  intro V
  let Z (r : ℕ) := referenceUV_torusFourSourceDifferenceOrderMass r L hL M h (n+p) n v κ
  have hTr : (∑' r, γ^r*referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h (n+p) n v κ) ≤ 64*T := by
    calc
      _ ≤ ∑' r, 64*(γ^r*Z r) := by
        apply ENNReal.tsum_le_tsum
        intro r
        exact (mul_le_mul' le_rfl (referenceUV_torusScalarTraceDifferenceOrderMass_le r L hL M h
          (n+p) n v hv κ)).trans_eq (by unfold Z; ac_rfl)
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hT
  have h := referenceUV_torusSmoothedScalarDifferenceSeries_le_of_traceMass L hL M h (n+p) n hp hn
    v hv hev C hC hbound κ hκ γ (4*B) (64*T) A A'
    (referenceUV_torusSmoothedScalarDifferenceOrderMass_zero_le L hL M h n p v hv hev κ B hB)
    hTr hA hA' hsmall
  exact h.trans_eq (by change 2*(4*B+γ*(9*ENNReal.ofReal C*V*(64*T))) = _; ring)

end TiltedIsing.Impl.RG
