-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneRowsNeutral

/-! # Flavour neutrality along the setwise plane recurrence -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- A setwise successor generated from neutral prepared words vanishes on
charged outputs, at each bounded source order. -/
theorem packet9RouteBReference_generatedWord_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (B : SelectedPlaneWords)
    (hRatio : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (hFinite : ∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      IsFiniteMeasure (B f n β col).variation)
    (hB : ∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B f n β col = 0)
    {f n : ℕ} (hf : 2 ≤ f) (hn : n ≤ M) (β : Fin f → SelectedPlaneLeg)
    (col : Fin n → Fin 3) (ν : VM f n) (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β))
    (hInt : ∀ d : SelectedPlaneShape (m := n) β,
      let A := selectedPlaneOccurrenceFamily d
      let W := selectedPlaneVertexInput d B col
      ∀ H : histories d,
        Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
          selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
          ((referenceUV_coefficientProduct W).variation.prod
            (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)))))
    (hSum : ∀ E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := n) β =>
        selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0, by omega⟩) E) (ν E)) : ν = 0 := by
  apply VectorMeasure.ext
  intro E hE
  rw [← (hSum E hE).tsum_eq, VectorMeasure.zero_apply]
  have hRow (d : SelectedPlaneShape (m := n) β) :
      selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0, by omega⟩) = 0 := by
    have hf' (i : Fin (d.r+1)) : 2 ≤ d.fields i := by
      obtain ⟨a,ha⟩ := d.fields_even i
      have hp := d.fields_positive i
      omega
    have hOrder : ∑ i, d.sources i = n := by
      simpa only [Fintype.card_sigma, Fintype.card_fin] using (Fintype.card_congr d.sourceSlots).symm
    have hn' (i : Fin (d.r+1)) : d.sources i ≤ M := by
      have hi := Finset.single_le_sum (f := d.sources) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hOrder] at hi
      exact hi.trans hn
    letI (i : Fin (d.r+1)) : IsFiniteMeasure (selectedPlaneVertexInput d B col i).variation :=
      hFinite _ _ (hf' i) (d.fields_even i) (hn' i) ..
    exact selectedPlaneOccurrenceRow_eq_zero_of_not_neutral D g j hRatio d B col _
      (fun i => hB _ _ (hf' i) (d.fields_even i) (hn' i) _ _) hβ (hInt d)
  simp only [hRow, VectorMeasure.zero_apply, tsum_zero]

/-- Starting from the pinned seed, the setwise plane recurrence
propagates flavour neutrality through every shell and every source
length under consideration. -/
theorem packet9RouteBReference_planeState_neutral_of_seed_and_step
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (M : ℕ)
    (V : RouteBReferenceOrders) (hfin) (hV : V.PinnedViaUV D) (T : State)
    (hRatio : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (hSeed : ∀ f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      T 0 f n β col = packet9RouteBReferencePlaneSeed D g c V hfin f n β col)
    (hFinite : ∀ j f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      IsFiniteMeasure (prepared D g j (T j) f n β col).variation)
    (hStep : ∀ j f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
      let B := prepared D g j (T j)
      (∀ d : SelectedPlaneShape (m := n) β,
        let A := selectedPlaneOccurrenceFamily d
        let W := selectedPlaneVertexInput d B col
        ∀ H : histories d,
          Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
            selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick
              (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
              (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
              (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
            ((referenceUV_coefficientProduct W).variation.prod
              (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) ∧
      ∀ E, MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := n) β =>
          selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0, by omega⟩) E)
          (T (j+1) f n β col E)) :
    ∀ j f n, 2 ≤ f → Even f → n ≤ M → ∀ β col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → T j f n β col = 0 := by
  intro j
  induction j with
  | zero =>
    intro f n hf he hn β col hβ
    rw [hSeed f n hf he hn]
    exact packet9RouteBReferencePlaneSeed_eq_zero_of_not_neutral D g c V hfin hV hf he β col hβ
  | succ j ih =>
    intro f n hf he hn β col hβ
    obtain ⟨hInt, hSum⟩ := hStep j f n hf he hn β col
    refine packet9RouteBReference_generatedWord_eq_zero_of_not_neutral D g j M
      (prepared D g j (T j)) (hRatio j) (hFinite j) ?_ hf hn β col _ hβ hInt hSum
    intro f' n' hf' he' hn' β' col' hβ'
    exact packet9RouteBReference_prepared_eq_zero_of_not_neutral D g j (T j) β' col' hβ'
      (ih f' n' hf' he' hn' β' col' hβ')

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
