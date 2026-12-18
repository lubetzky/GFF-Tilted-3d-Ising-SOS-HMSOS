-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate

/-! # Transport of L4 through the scalar occurrence update -/

public section

open MeasureTheory TiltedIsing.Impl.Height
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem receiverVertexInput_eq_of_positiveFields
    {B B' : SelectedPlaneWords} (hB : ∀ f, 0 < f → B' f = B f)
    {f n : ℕ} {β : ReceiverLegs f} (d : SelectedPlaneShape (m := n) β)
    (col : Fin n → Fin 3) :
    selectedPlaneVertexInput d B' col = selectedPlaneVertexInput d B col := by
  funext l
  simp only [selectedPlaneVertexInput, hB _ (d.fields_positive l)]

private theorem receiverOccurrenceRow_eq_of_positiveFields
    {B B' : SelectedPlaneWords} (hB : ∀ f, 0 < f → B' f = B f)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {f n : ℕ} {β : ReceiverLegs f} (d : SelectedPlaneShape (m := n) β)
    (col : Fin n → Fin 3) (o : Slots f n) :
    selectedPlaneOccurrenceRow d D g j B' col o = selectedPlaneOccurrenceRow d D g j B col o := by
  unfold selectedPlaneOccurrenceRow
  rw [receiverVertexInput_eq_of_positiveFields hB]

private theorem receiverActivity_eq_of_positiveFields
    {B B' : SelectedPlaneWords} (hB : ∀ f, 0 < f → B' f = B f)
    (M : ℕ) (κ ρ : ℝ) (j : ℕ) (p : PlaneInputIndex) :
    boundedSourceInputActivity M κ ρ 1 j B' p = boundedSourceInputActivity M κ ρ 1 j B p := by
  rcases p with ⟨f, n, β, col⟩
  dsimp only [boundedSourceInputActivity]
  split
  next h => rw [hB f h.2.1]
  next => rfl

private theorem receiverSuccessor_of_positiveFields
    {D : AdaptedInfraredCutoffData} {g : ℝ} {M j : ℕ}
    {B B' U U' next next' : SelectedPlaneWords}
    (hB : ∀ f, 0 < f → B' f = B f)
    (hU : ∀ f, 0 < f → U' f = U f)
    (hNext : ∀ f, 0 < f → next' f = next f)
    (h : RouteBReceiverSuccessor D g M j B U next) :
    RouteBReceiverSuccessor D g M j B' U' next' := by
  dsimp only [RouteBReceiverSuccessor] at h ⊢
  obtain ⟨W, hRows, hZero⟩ := h
  refine ⟨W, ?_, ?_⟩
  · intro f n hf he hn β col
    have hPos : 0 < f := by omega
    simpa only [hB f hPos, hU f hPos, hNext f hPos, routeBReceiverHistoryIntegrable,
      receiverVertexInput_eq_of_positiveFields hB,
      receiverOccurrenceRow_eq_of_positiveFields hB] using hRows f n hf he hn β col
  · intro f hf he col
    obtain ⟨hFin, hRead⟩ := hZero f hf he col
    refine ⟨hFin, fun α μ hμ => ?_⟩
    have hPos : 0 < f := by omega
    simpa only [receiverAction, prepared, hNext f hPos] using hRead α μ hμ

private theorem receiverLocalizedRowsAt_of_positiveFields
    {D : AdaptedInfraredCutoffData} {g κ ρ C : ℝ} {M j : ℕ}
    {B B' U U' ordinary next next' : SelectedPlaneWords}
    (hB : ∀ f, 0 < f → B' f = B f)
    (hU : ∀ f, 0 < f → U' f = U f)
    (hNext : ∀ f, 0 < f → next' f = next f)
    (h : RouteBReceiverLocalizedRowsAt D g κ ρ C M j B U ordinary next) :
    RouteBReceiverLocalizedRowsAt D g κ ρ C M j B' U' ordinary next' := by
  dsimp only [RouteBReceiverLocalizedRowsAt] at h ⊢
  obtain ⟨hRatio, hOrd, hAct, hInt, hOrdEq, hTest, hStep⟩ := h
  refine ⟨hRatio, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [receiverActivity_eq_of_positiveFields hB] using hOrd
  · intro n hn
    simpa only [receiverActivity_eq_of_positiveFields hB] using hAct n hn
  · intro f n β col d hn hne
    simpa only [routeBReceiverHistoryIntegrable, receiverVertexInput_eq_of_positiveFields hU]
      using hInt β col d hn hne
  · intro f hf he β col
    rw [hB f (by omega)]
    exact hOrdEq f hf he β col
  · intro m hm a k
    simpa only [routeBTestedPlaneOccurrence, receiverOccurrenceRow_eq_of_positiveFields hU]
      using hTest m hm a k
  · exact receiverSuccessor_of_positiveFields hB hU hNext hStep

/-- The scalar update preserves the L4 laws on the state used for the
tested shell read, including the conserved ordinary successor. -/
theorem routeBReceiverLocalizedAt_of_positiveFields
    {D : AdaptedInfraredCutoffData} {g κ ρ C : ℝ} {M j : ℕ} {T T' Uord : State}
    (hFields : ∀ j f, 0 < f → T' j f = T j f)
    (h : RouteBReceiverLocalizedAt D g κ ρ C M T Uord j) :
    RouteBReceiverLocalizedAt D g κ ρ C M T' Uord j := by
  have hB (f : ℕ) (hf : 0 < f) : prepared D g j (T' j) f = prepared D g j (T j) f := by
    funext n β col
    simp only [prepared, hFields j f hf]
  have hU (f : ℕ) (hf : 0 < f) :
      routeBReceiverAlternated (prepared D g j (T' j)) f =
        routeBReceiverAlternated (prepared D g j (T j)) f := by
    funext n β col
    simp only [routeBReceiverAlternated, hB f hf]
  exact receiverLocalizedRowsAt_of_positiveFields hB hU (hFields (j+1)) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
