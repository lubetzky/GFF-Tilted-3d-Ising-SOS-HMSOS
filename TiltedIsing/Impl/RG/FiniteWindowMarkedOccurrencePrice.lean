-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceMass
import all TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceVariation
import Mathlib.Tactic

/-! # The uniform word price on the actual period occurrence -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.Grassmann

/-- The prepared word prices give a uniform variation bound on each actual scalar Wick
occurrence at its period-dependent ratio. This uses the zero spatial exponent of
the scalar occurrence envelope. -/
theorem packet9MarkedPeriodOccurrence_variation_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ R * L → ‖z L‖ ≤ 1 / 2 →
        let T := packet7InitialRadius D / 2 * L
        ∀ [Fact (0 < R * T)] {m : ℕ} (anchor : Fin m)
          (o : Packet9MarkedOccurrence m) (U : SelectedPlaneWords)
          (M : PlaneInputIndex → ℝ≥0∞) (hM : ∀ p, M p < ⊤),
        let d := o.2.2.1
        let u := selectedPlaneVertexInput d U o.2.1
        (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R * T) 0 (R • y) ∂(u k).variation) ≤
          M (inputTuple o.2.1 d.r ⟨d, rfl⟩ k)) →
        (packet9MarkedPeriodOccurrence D anchor j z L U o).variation univ ≤
          packet9MarkedOccurrenceEnvelope B j M o.2.1 d := by
  obtain ⟨B, κ, hB, hκ, hMass⟩ := selectedPositionTorusMarkedHistory_variation_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i j z D R L hL hSide hz T _ m anchor o U M hM d u hU
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI nonemptyInput (k : Fin (d.r + 1)) : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨.inl ⟨0, d.fields_positive k⟩⟩
  have hFin (k : Fin (d.r + 1)) :
      (∫⁻ y, referenceUV_torusSteinerWeight (R * T) 0 (R • y) ∂(u k).variation) < ⊤ :=
    (hU k).trans_lt (hM _)
  letI finiteInput (k : Fin (d.r + 1)) : IsFiniteMeasure (u k).variation := by
    refine ⟨?_⟩
    rw [← lintegral_one]
    exact (lintegral_mono
      (fun x => referenceUV_torusSteinerWeight_one_le (R * T) 0 le_rfl (R • x))).trans_lt (hFin k)
  let dirs := fun k l => selectedPlaneDirections (d.legs k l)
  have hDirs (k : Fin (d.r + 1)) (l : Fin (d.fields k)) : (dirs k l).length ≤ 2 := by
    simpa only [dirs, selectedPlaneDirections, List.length_append, List.length_replicate,
      Fin.sum_univ_two] using (d.legs k l).2.property
  have h := hMass i (z L) j hz hL hSide 0 le_rfl hκ.le (selectedPlaneOccurrenceFamily d)
    d.pick (markedOccurrence_blackVertex d) (markedOccurrence_whiteVertex d) o.2.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs hDirs d.fields_even d.sourceSlots
    (.inr anchor) u (selectedPlaneOccurrenceFactor d) hFin
  simp only [packet9MarkedPeriodOccurrence, dite_eq_left hL]
  refine h.trans ?_
  unfold packet9MarkedOccurrenceEnvelope
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  exact mul_le_mul' (Finset.prod_le_prod' (fun k _ => hU k)) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
