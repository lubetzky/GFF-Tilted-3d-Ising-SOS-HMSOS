-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasEnhancedWeight
public import TiltedIsing.Impl.Sos.OverlapGasLocalTV

/-! # Measure form of independent deletion and switching
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. This connects the actual normalized two-copy PMF
to the measure hypotheses of the connecting-union budget.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open MeasureTheory
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}
variable [MeasurableSpace (GasAllowedPair (G := G) L M)]
  [MeasurableSingletonClass (GasAllowedPair (G := G) L M)]

/-- The probability envelope of a prescribed complete pair, in measure form. -/
theorem pairDeletion_measure (π : Law z L) (ρ : Law z M) (ξ : Family G × Family G) :
    (pairLaw π ρ).toMeasure {p | ξ.1.1 ⊆ p.1.1.1 ∧ ξ.2.1 ⊆ p.2.1.1} ≤
      ENNReal.ofReal (specifiedPairWeight z ξ) := by
  rw [ofReal_specifiedPairWeight]
  apply (le_of_eq ?_).trans (pairDeletion_collection π ρ ξ.1.1 ξ.2.1)
  rw [PMF.toMeasure_apply_eq_tsum,← tsum_subtype]
  rfl

/-- The real switching probability equals the measure of its actual event. -/
theorem switchConnectionProbability_eq_measure (π : Law z L) (ρ : Law z M)
    (A : Set G.Carrier) :
    switchConnectionProbability π ρ A =
      ((pairLaw π ρ).toMeasure {p | gasSwitchExceptional A p}).toReal := by
  rw [PMF.toMeasure_apply_eq_tsum,ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro p
    dsimp only [Set.indicator,Set.mem_setOf_eq]
    by_cases hp : gasSwitchExceptional A p
    · simpa only [Set.mem_setOf_eq,hp,ite_true] using (pairLaw_toReal π ρ p).symm
    · simp [hp]
  · intro p
    by_cases hp : gasSwitchExceptional A p
    · simpa only [Set.indicator,Set.mem_setOf_eq,hp,ite_true] using (pairLaw π ρ).apply_ne_top p
    · simp [Set.indicator,hp]

/-- Real probability of any event in the actual independent pair law. -/
theorem pairLaw_event_toReal (π : Law z L) (ρ : Law z M)
    (E : Set (GasAllowedPair (G := G) L M)) :
    ((pairLaw π ρ).toMeasure E).toReal =
      ∑' p, if p ∈ E then pairProbability π ρ p else 0 := by
  rw [PMF.toMeasure_apply_eq_tsum,ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro p
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp,ite_true,hp,pairLaw_toReal]
    · simp only [Set.indicator_of_notMem hp,ite_false,hp,ENNReal.toReal_zero]
  · intro p
    by_cases hp : p ∈ E
    · simpa only [Set.indicator_of_mem hp] using (pairLaw π ρ).apply_ne_top p
    · simpa only [Set.indicator_of_notMem hp] using (ENNReal.zero_ne_top : (0:ENNReal) ≠ ⊤)

/-- A measure bound for the switching exception yields the local full-type
TV estimate, with its source factor two. -/
theorem localTypeVariation_le_of_measureBound (π : Law z L) (ρ : Law z M)
    (A : Set G.Carrier) {v : ℝ} (hv : 0 ≤ v)
    (h : (pairLaw π ρ).toMeasure {p | gasSwitchExceptional A p} ≤ ENNReal.ofReal v) :
    localTypeVariation π ρ A ≤ ENNReal.ofReal (2*v) := by
  apply (localTypeVariation_le_switchConnection π ρ A).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  rw [switchConnectionProbability_eq_measure]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hv)

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
end
