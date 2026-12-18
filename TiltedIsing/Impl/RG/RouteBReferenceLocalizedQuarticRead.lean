-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim

/-! # The two quartic evaluations in the ordinary contact comparison -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The ordinary quartic subtraction reads just the alternating mass at zero
jets. In particular its contact comparison is independent of the momenta. -/
theorem packet9RouteB_receiverLocalAction_quartic
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (col : Fin 0 → Fin 3) (α : Fin 4 → Bool × Bool) (p : Slots 4 0 → Plane) :
    receiverLocalAction D U col α p =
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        U 4 0 (fun l => (α (π l), JetMultiIndex.zero)) col Set.univ := by
  classical
  unfold receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let β₀ : ReceiverLegs 4 := fun l => (α (π l), JetMultiIndex.zero)
  rw [Finset.sum_eq_single β₀]
  · have h : (fun l => (β₀ l).1) = α ∘ π := rfl
    rw [ite_eq_left h, one_mul]
    simp [receiverLocal, planeTrimLocal, ordinaryJetOrder, β₀, selectedPlaneDirections, JetMultiIndex.zero]
  · intro β _ hβ
    by_cases h : (fun l => (β l).1) = α ∘ π
    · have hd : ordinaryJetOrder (selectedPlaneDirections ∘ β) ≠ 0 := by
        intro he
        exact hβ (funext fun l => Prod.ext (congrFun h l) (receiverOrderZero_jetZero β he l))
      simp [receiverLocal, planeTrimLocal, hd]
    · simp [h]
  · simp

/-- The ordinary quartic atom reads as its signed prescribed coefficient
on the same ordered zero jets. -/
theorem packet9RouteB_receiverContactAction_quartic
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (col : Fin 0 → Fin 3) (α : Fin 4 → Bool × Bool) (p : Slots 4 0 → Plane) :
    receiverAction D (receiverContact D g 0 j) col α p =
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        nativePositionPrescribedOrdinaryContacts D g j (.inr (α ∘ π)) := by
  classical
  unfold receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let β₀ : ReceiverLegs 4 := fun l => (α (π l), JetMultiIndex.zero)
  rw [Finset.sum_eq_single β₀]
  · have h : (fun l => (β₀ l).1) = α ∘ π := rfl
    rw [ite_eq_left h, one_mul]
    change receiverLeaf D (VectorMeasure.dirac 0 (if ∀ l, (β₀ l).2 = JetMultiIndex.zero then
        nativePositionPrescribedOrdinaryContacts D g j (.inr (α ∘ π)) else 0))
      (selectedPlaneDirections ∘ β₀) _ = _
    rw [receiverLeaf_dirac_of_zeroDirections D _ β₀ (by
      intro l
      simp [β₀, selectedPlaneDirections, JetMultiIndex.zero])]
    simp [β₀]
  · intro β _ hβ
    by_cases h : (fun l => (β l).1) = α ∘ π
    · have hj : ¬∀ l, (β l).2 = JetMultiIndex.zero :=
        fun hz => hβ (funext fun l => Prod.ext (congrFun h l) (hz l))
      simp [receiverContact, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, h, hj]
    · simp [h]
  · simp

/-- For the quartic contact it suffices to identify the untrimmed ordinary
symbol at zero momentum. Every differentiated row vanishes at that point. -/
theorem packet9RouteB_receiverLocalAction_quartic_eq_atZero
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (col : Fin 0 → Fin 3) (α : Fin 4 → Bool × Bool) (p : Slots 4 0 → Plane) :
    receiverLocalAction D U col α p = receiverAction D U col α 0 := by
  classical
  unfold receiverAction receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun β _ =>
    congrArg (fun z : ℂ => (if (fun l => (β l).1) = α ∘ π then 1 else 0) * z) ?_
  have hZero : (0 : Slots 4 0 → Plane) ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)) = 0 := rfl
  rw [hZero]
  change planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
    (selectedPlaneDirections ∘ β) (U 4 0 β col) _ =
      (∏ l : Fin 4, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        0 ((selectedPlaneDirections ∘ β) l)) *
        planeLeafReadout (r := 0) (f := fun _ => 4) (src := fun _ => 0) (v := 0)
          (packet7C3Parameters D) (packet7C3PositionScale_pos D) (U 4 0 β col) 0
  rw [planeLeafReadout_zero_momentum]
  by_cases hd : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
  · have hNil : ∀ l, selectedPlaneDirections (β l) = [] :=
      (ordinaryJetOrder_eq_zero_iff (selectedPlaneDirections ∘ β)).mp hd
    simp [planeTrimLocal, hd, hNil, planeDerivFactor]
  · have hExists : ∃ l, (selectedPlaneDirections ∘ β) l ≠ [] := by
      simpa only [not_forall] using mt (ordinaryJetOrder_eq_zero_iff _).mpr hd
    obtain ⟨l, hl⟩ := hExists
    have hFactor : planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        0 ((selectedPlaneDirections ∘ β) l) = 0 := by
      cases h : (selectedPlaneDirections ∘ β) l with
      | nil => exact (hl h).elim
      | cons a dl => simp [planeDerivFactor, planeLinePairing]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hFactor]
    simp [planeTrimLocal, hd]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
