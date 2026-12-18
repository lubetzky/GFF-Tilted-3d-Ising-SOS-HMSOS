-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedScalarFourier
import TiltedIsing.Impl.RG.FiniteWindowTwoRunCountableOccurrenceRows

/-! # Signed scalar output of a Taylor-localized receiver -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The signed series fixes the two-source scalar component of the
receiving state. Its variation is bounded by the absolute row series.
Changing that component leaves all incoming localized words intact. -/
theorem routeB_localizedScalarState_of_absoluteRows
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (hκ : 0 ≤ κ)
    (hRows : absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (V j))) :
    ∃ S : State,
      (∀ j f, 0 < f → S j f = V j f) ∧
      (∀ j, receiverWords D g c j (S j) = receiverWords D g c j (V j)) ∧
      ∀ j col,
        let R := receiverWords D g c j (S j)
        IsFiniteMeasure (S j 0 2 Fin.elim0 col).variation ∧
        ∀ E, MeasurableSet E →
          HasSum (fun o : SelectedP180ShapeHistory =>
            selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o E)
            (S j 0 2 Fin.elim0 col E) := by
  classical
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  let row j col (o : SelectedP180ShapeHistory) :=
    selectedP180PlaneOccurrenceTerm D g j (receiverWords D g c j (V j)) col (.inr 1) o
  have hMass (j : ℕ) (col : Colour) := routeB_localizedScalarVariation_of_absoluteRows
    D g κ _ hκ hRows j col
  choose M hSum _ using fun j col => p180CountableSumPairMeasures (row j col) (hMass j col)
  let S : State := fun j f m =>
    match f, m with
    | 0, 2 => fun _ col => M j col
    | f+1, m => V j (f+1) m
    | 0, m => V j 0 m
  have hPos (j f : ℕ) (hf : 0 < f) : S j f = V j f := by
    cases f with
    | zero => omega
    | succ f => rfl
  have hReceiver (j : ℕ) : receiverWords D g c j (S j) = receiverWords D g c j (V j) := by
    funext f m β col
    unfold receiverWords
    split
    next h =>
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold receiverBranchRow
      congr 1
      unfold prepared
      rw [hPos j f h.2.1]
    next => rfl
  refine ⟨S, hPos, hReceiver, ?_⟩
  intro j col
  dsimp only
  rw [hReceiver j]
  change IsFiniteMeasure (M j col).variation ∧
    ∀ E, MeasurableSet E → HasSum (fun o => row j col o E) (M j col E)
  refine ⟨⟨?_⟩, fun E _ => hSum j col E⟩
  have hVar : (M j col).variation ≤ Measure.sum (fun o => (row j col o).variation) := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    rw [Measure.sum_apply _ hE, ← (hSum j col E).tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum fun o => VectorMeasure.enorm_measure_le_variation _ _)
  have hBound := hVar Set.univ
  rw [Measure.sum_apply _ MeasurableSet.univ] at hBound
  exact hBound.trans_lt (lt_top_iff_ne_top.mpr (hMass j col))

/-- Once the signed shape comparison is available, the scalar component
needed by the full Item 5 readout can be built from the same rows. -/
theorem routeBFullReadout_of_absoluteRows_and_shapeFourier
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    {K : Packet3.KernelChart} (v : ℂ) (X : Packet3.Item5PrescribedExpansion K)
    (hκ : 0 ≤ κ) :
    let R j := receiverWords D g c j (V j)
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun d : SelectedP180ScalarShape => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j (R j) ![i,t] (.inr 1)])
        (p180Item5Plane v X j i t k)) →
    ∃ S : State, (∀ j f, 0 < f → S j f = V j f) ∧
      (∀ j, receiverWords D g c j (S j) = R j) ∧
      P180FullReadout D S r (p180Item5Plane v X) := by
  intro R hRows hFourier
  obtain ⟨S, hPos, hRecv, hSum⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c V hκ hRows
  have hEq : (fun j => receiverWords D g c j (S j)) = R := funext hRecv
  refine ⟨S, hPos, hRecv, ?_⟩
  apply routeBFullReadout_of_localizedReceiver_and_shapeFourier D g κ r c S v X hκ
    (fun j col => (hSum j col).1)
  · rw [hEq]
    exact hRows
  · exact fun j E hE col => (hSum j col).2 E hE
  · simp only [hRecv]
    exact hFourier

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
