-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedLineCost
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity

/-! # Summing the original signed histories of a mixed retained subset -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

noncomputable section

/-- The outgoing coefficient on a retained subset consists of the original
signed history rows, all paired with their absolute retained positions.
The caller places the ordinary-order factorial in the scalar factor. -/
@[expose] def stagedMixedRetainedCoefficient_atPrescribedRatio (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (factor : ℂ) : VM K.degree 0 :=
  ∑ h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o K h factor

/-- The retained signed coefficient specialized to the selected finite-window ratio. -/
@[expose] def stagedMixedRetainedCoefficient (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (factor : ℂ) : VM K.degree 0 :=
  ∑ h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    stagedMixedRetainedHistoryRow w g j tt o K h factor

/-- The mixed coefficient is finite before taking the total-variation
bound, including for a subset with no connected histories. -/
theorem stagedMixedRetainedCoefficient_finite_atPrescribedRatio (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (factor : ℂ) : IsFiniteMeasure (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor).variation := by
  let Hist := JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex
  let row (h : Hist) := stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o K h factor
  haveI (h : Hist) : IsFiniteMeasure (row h).variation :=
    (stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w ζ j tt o K h factor).2.1
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ row)

/-- The selected-ratio retained signed coefficient has finite variation. -/
theorem stagedMixedRetainedCoefficient_finite (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (factor : ℂ) : IsFiniteMeasure (stagedMixedRetainedCoefficient w g j tt o K factor).variation :=
  stagedMixedRetainedCoefficient_finite_atPrescribedRatio w (zAt w g j) j tt o K factor

/-- The total variation costs the original capacity count of signed
histories. The number of integrated ordinary vertices determines the scale
penalty in the common row factor. -/
theorem stagedMixedRetainedCoefficient_variation_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
          (factor : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          let cap := fun i => (tt i).f - (K.slots i).card
          (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o' K factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees cap) : ℝ≥0∞) *
                (‖factor‖ₑ * ENNReal.ofReal ((B / R) ^ p * ((384 / Real.pi ^ 2) * R) ^ (K.pairs - p) *
                  (2 * R) ^ ((∑ l, (d l).length) + ∑ l, (e l).length)))) := by
  classical
  obtain ⟨B, hB, hRow⟩ := stagedMixedRetainedHistoryRow_normalized_variation_le_atPrescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i ζ j L hL N w R hz hs r p tt root o K factor o' d e cap
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let row (h : Hist) := stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o' K h factor
  let cost := ‖factor‖ₑ * ENNReal.ofReal ((B / R) ^ p * ((384 / Real.pi ^ 2) * R) ^ (K.pairs - p) *
    (2 * R) ^ ((∑ l, (d l).length) + ∑ l, (e l).length))
  have hCapacity (k : Fin (r + 1)) :
      Nat.card {v : Fin K.pairs ⊕ Fin K.pairs // Sum.elim A.blackVertex A.whiteVertex v = k} =
        cap k := by
    let placement := Classical.choice (centeredProjected_placement_exists K.slots)
    change _ = (tt k).f - (K.slots k).card
    rw [← placement.property.2]
    exact referenceUV_torusPlaced_capacity (fun i => (tt i).β) placement.val K.balanced k
  have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
  rw [funext hCapacity] at hCard
  have hVariation :=
    referenceUV_weightedVariation_finsetSum_le Finset.univ row (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_one] at hVariation
  refine hVariation.trans ?_
  calc
    _ ≤ ∑ _h : Hist, (∏ t, (tt t).kernel.variation Set.univ) * cost := by
      refine Finset.sum_le_sum fun h _ => ?_
      exact hRow i ζ j L hL N hz hs tt root o K h factor
    _ = (∏ t, (tt t).kernel.variation Set.univ) * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ac_rfl
    _ ≤ _ := by
      rw [← Nat.card_eq_fintype_card]
      exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

/-- The prescribed-ratio variation bound specialized to the selected finite-window ratio. -/
theorem stagedMixedRetainedCoefficient_variation_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
          (factor : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          let cap := fun i => (tt i).f - (K.slots i).card
          (stagedMixedRetainedCoefficient w g j tt o' K factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees cap) : ℝ≥0∞) *
                (‖factor‖ₑ * ENNReal.ofReal ((B / R) ^ p * ((384 / Real.pi ^ 2) * R) ^ (K.pairs - p) *
                  (2 * R) ^ ((∑ l, (d l).length) + ∑ l, (e l).length)))) := by
  obtain ⟨B, hB, hPrescribed⟩ := stagedMixedRetainedCoefficient_variation_le_atPrescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w R hz hs r p tt root o K factor
  exact hPrescribed i (zAt w g j) j L hL N hz hs tt root o K factor

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
