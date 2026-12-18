-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorOrder
public import TiltedIsing.Impl.RG.RouteBReferenceContractedRootDatum
import TiltedIsing.Impl.RG.RouteBSelectedIncomingCutRead
import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums

/-! # The conserved receiver grouped by its actual plane occurrences -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The pairless unary term is the carry. Every other occurrence has
the arity and even child degrees of a contracted datum. -/
@[expose] def routeB_planeOccurrenceDegreeKey {f m : ℕ}
    {β : ReceiverLegs f} (d : SelectedPlaneShape (m := m) β) :
    Option RouteBContractedDegreeKey :=
  if d.r = 0 ∧ d.q = 0 then none
  else some ⟨d.r, fun v => d.fields v - 2, fun v => by
    have hMin : 2 ≤ d.fields v := by
      have hPos := d.fields_positive v
      obtain ⟨k, hk⟩ := d.fields_even v
      omega
    simpa only [Nat.sub_add_cancel hMin] using d.fields_even v⟩

/-- The setwise plane successor at conserved transfer has the signed
Fourier sum grouped by arity and child degree. Each summand uses the
original exterior and ordered source slots of the occurrence. -/
theorem routeB_conservedPlaneReceiver_hasSum_degree
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {f m : ℕ} (a : Slots f m) (B V : SelectedPlaneWords)
    (col : Fin m → Fin 3) (γ : Fin f → Bool × Bool) (μ : Slots f m → Plane)
    (hμ : ∑ k, μ k = 0) :
    let I := Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β
    let row (d : I) := selectedPlaneOccurrenceRow d.2 D g j B col a
    (∀ β : ReceiverLegs f,
      (∑' d : SelectedPlaneShape (m := m) β,
        (selectedPlaneOccurrenceRow d D g j B col a).variation Set.univ) ≠ ⊤) →
    (∀ (β : ReceiverLegs f) E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := m) β =>
        selectedPlaneOccurrenceRow d D g j B col a E) (V f m β col E)) →
    (∀ (d : I) (i : Fin (d.2.r+1)), IsFiniteMeasure (selectedPlaneVertexInput d.2 B col i).variation) →
    (∀ (d : I) (H : histories d.2),
      Integrable (fun y : PlacedBlocks d.2.fields d.2.sources ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d.2 *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d.2) d.2.pick
            (selectedPlaneBlackColour d.2) (selectedPlaneWhiteColour d.2)
            (fun i l => selectedPlaneDirections (d.2.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d.2) d.2.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d.2 B col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    let read (d : I) :=
      ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
        if Prod.fst ∘ d.1 = γ ∘ π then
          routeB_retainedExteriorRead D g j d.2 B col (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
        else 0
    HasSum (fun k => ∑' d : {d : I // routeB_planeOccurrenceDegreeKey d.2 = k}, read d.val)
      (receiverAction D V col γ μ) := by
  classical
  intro I row hMass hSet hFinite hInt read
  let fibre (β : ReceiverLegs f) : {d : I // d.1 = β} ≃ SelectedPlaneShape (m := m) β :=
    ⟨fun d => d.property ▸ d.val.2, fun d => ⟨⟨β,d⟩,rfl⟩,
      by rintro ⟨⟨β',d⟩,h⟩; cases h; rfl, fun _ => rfl⟩
  have hRow (β : ReceiverLegs f) (d : {d : I // d.1 = β}) :
      row d.val = selectedPlaneOccurrenceRow (fibre β d) D g j B col a := by
    rcases d with ⟨⟨β',d⟩,h⟩
    cases h
    rfl
  have hMass' (β : ReceiverLegs f) :
      (∑' d : {d : I // d.1 = β}, (row d.val).variation Set.univ) ≠ ⊤ := by
    rw [tsum_congr (fun d : {d : I // d.1 = β} =>
      congrArg (fun v : VM f m => v.variation Set.univ) (hRow β d))]
    exact ((fibre β).tsum_eq (fun d =>
      (selectedPlaneOccurrenceRow d D g j B col a).variation Set.univ)).trans_ne (hMass β)
  have hSet' (β : ReceiverLegs f) (E : Set (Pos f m)) (hE : MeasurableSet E) :
      HasSum (fun d : {d : I // d.1 = β} => row d.val E) (V f m β col E) := by
    refine ((fibre β).hasSum_iff.mpr (hSet β E hE)).congr_fun fun d => ?_
    exact congrArg (fun v : VM f m => v E) (hRow β d)
  have hSum := routeB_receiverAction_hasSum_of_signedCutFibres D V col
    (Sigma.fst : I → ReceiverLegs f) row hMass' hSet' γ μ
  have hRead : HasSum read (receiverAction D V col γ μ) := by
    refine hSum.congr_fun fun d => ?_
    unfold read receiverAlt
    refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
    rw [Finset.sum_eq_single d.1]
    · simp only [if_pos rfl]
      let p := μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m))
      have hp : ∑ k, p k = 0 :=
        (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin m))) μ).trans hμ
      have (i : Fin (d.2.r+1)) := hFinite d i
      have hFourier := packet9ReferenceFieldOccurrenceFourier_of_historyIntegrability
        D g j hz d.2 B col a p hp (hInt d)
      change (if (fun l => (d.1 l).1) = γ ∘ π then
          routeB_retainedExteriorRead D g j d.2 B col p else 0) =
        (if (fun l => (d.1 l).1) = γ ∘ π then 1 else 0) *
          receiverLeaf D (row d) (selectedPlaneDirections ∘ d.1) p
      by_cases h : (fun l => (d.1 l).1) = γ ∘ π
      · simp only [h, ite_true, one_mul]
        change routeB_retainedExteriorRead D g j d.2 B col p =
          receiverLeaf D (row d) (selectedPlaneDirections ∘ d.1) p
        unfold routeB_retainedExteriorRead receiverLeaf planeLeafSymbolTerm planeLeafReadout
        rw [show row d = selectedPlaneOccurrenceRow d.2 D g j B col a from rfl]
        unfold planeLeafPhase
        rw [show (fun y : Pos f m => ∏ l, Complex.exp (planeLinePairing (packet7C3Parameters D)
          (packet7C3PositionScale_pos D) (p l) (y l))) = planeRetainedTest
            (packet7C3Parameters D) (planeHalf_pos D) p from rfl, hFourier]
        rfl
      · simp [h]
    · intro β _ hβ
      simp [hβ]
    · simp
  exact hRead.tsum_fiberwise (fun d => routeB_planeOccurrenceDegreeKey d.2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
