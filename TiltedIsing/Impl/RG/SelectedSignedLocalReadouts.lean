-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import TiltedIsing.Impl.Reference.PlaneDatumTransfer
import TiltedIsing.Impl.Reference.PlanePerLabelDerivative
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import Mathlib.Tactic

@[expose] public section

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-! The selected receiver is expressed in the normalized local labels, with the same
ordinary and marked carriers used by the receiver action. -/

theorem q9OrdinaryLoc (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f : ℕ} (col : Fin 0 → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane) :
    receiverLocalAction D U col α p =
      ∑ β : ReceiverLegs f, planeLabelLoc D (fun _ : ReceiverLegs f => f)
        (fun b k => (b k).1) (fun b => selectedPlaneDirections ∘ b)
        (fun b => U f 0 b col) f β (labelOfColour D ∘ α)
        (fun i => jetLabelSign (labelOfColour D (α i)) • referenceWickAngularMomentum (p (.inl i))) := by
  let l := labelOfColour D ∘ α
  let u := fun i => jetLabelSign (l i) • referenceWickAngularMomentum (p (.inl i))
  have hpu : planeRetainedMomenta l u = p := by
    funext k
    cases k with
    | inl i =>
      change referenceWickCenterMomentum (jetLabelSign (l i) •
        (jetLabelSign (l i) • referenceWickAngularMomentum (p (.inl i)))) = _
      have hsq : jetLabelSign (l i) * jetLabelSign (l i) = 1 := by
        unfold jetLabelSign
        split <;> simp
      rw [smul_smul, hsq, one_smul, referenceWickCenterMomentum_angular]
    | inr i => exact Fin.elim0 i
  unfold receiverLocalAction receiverAlt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold planeLabelLoc
  rw [dite_eq_left (rfl : f = f)]
  simp only [Fin.cast_eq_self]
  refine Finset.sum_congr rfl fun π _ => ?_
  refine congrArg ((π.sign : ℂ) * ·) ?_
  have hh : (∀ x, planeColourOfLabel D (l (π x)) = (β x).1) ↔
      (fun k => (β k).1) = α ∘ π := by
    simp only [l, Function.comp_apply, planeColourOfLabel_labelOfColour]
    exact ⟨fun h => funext fun x => (h x).symm, fun h x => (congrFun h x).symm⟩
  have hπ : planeRetainedMomenta (l ∘ π) (u ∘ π) =
      p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)) := by
    rw [planeRetainedMomenta_comp, hpu] <;> rfl
  let d := selectedPlaneDirections ∘ β
  change (if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0) *
      receiverLocal D d (U f 0 β col) (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) =
    if ∀ x, planeColourOfLabel D (l (π x)) = (β x).1 then
      planeTrimLocal (packet7C3Parameters D) (planeHalf_pos D) d (U f 0 β col)
        (planeRetainedMomenta (l ∘ π) (u ∘ π)) else 0
  rw [hπ]
  by_cases he : (fun k => (β k).1) = α ∘ π
  · rw [ite_eq_left he, ite_eq_left (hh.mpr he), one_mul] <;> rfl
  · rw [ite_eq_right he, ite_eq_right (mt hh.mp he), zero_mul]

theorem q9MarkedLoc (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane) :
    receiverLocalAction D U col α p =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        U 2 1 (fun i => (α (π i), JetMultiIndex.zero)) col Set.univ := by
  unfold receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let b : ReceiverLegs 2 := fun i => (α (π i), JetMultiIndex.zero)
  rw [Finset.sum_eq_single b]
  · have h : (fun i => (b i).1) = α ∘ π := rfl
    rw [ite_eq_left h, one_mul]
    simp [receiverLocal, ordinaryJetOrder, b, selectedPlaneDirections, JetMultiIndex.zero]
  · intro β _ hb
    by_cases hl : (fun i => (β i).1) = α ∘ π
    · have hd : ordinaryJetOrder (selectedPlaneDirections ∘ β) ≠ 0 := by
        intro he
        apply hb
        exact funext fun i => Prod.ext (congrFun hl i) (receiverOrderZero_jetZero β he i)
      simp [receiverLocal, hd]
    · rw [ite_eq_right hl, zero_mul]
  · simp

theorem q9MarkedContactLoc (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (col : Fin 1 → Fin 3)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane) :
    receiverAction D (receiverContact D g c j) col α p =
      receiverLocalAction D (receiverContact D g c j) col α p := by
  unfold receiverAction receiverLocalAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  let q := p ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))
  suffices h : receiverLeaf D (receiverContact D g c j 2 1 β col)
      (selectedPlaneDirections ∘ β) q =
      receiverLocal D (selectedPlaneDirections ∘ β)
        (receiverContact D g c j 2 1 β col) q by
    exact congrArg (fun z : ℂ =>
      (if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0) * z) h
  by_cases ho : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
  · have hβ : ∀ k, selectedPlaneDirections (β k) = [] :=
      (ordinaryJetOrder_eq_zero_iff _).mp ho
    unfold receiverContact
    rw [receiverLeaf_dirac_of_zeroDirections D _ β hβ q]
    simp [receiverLocal, ho]
  · have hj : ¬∀ k, (β k).2 = JetMultiIndex.zero := by
      intro hz
      apply ho
      exact (ordinaryJetOrder_eq_zero_iff _).mpr fun k => by
        simp [selectedPlaneDirections, hz, JetMultiIndex.zero]
    simp [receiverContact, hj, receiverLeaf_zero, receiverLocal, ho]

theorem q9MarkedContact_signed_eval (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (col : Fin 1 → Fin 3)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane) :
    receiverAction D (receiverContact D g c j) col α p =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (receiverContact D g c j 2 1
          (fun i => (α (π i), JetMultiIndex.zero)) col) Set.univ := by
  rw [q9MarkedContactLoc, q9MarkedLoc]

theorem q9OrdinaryContact_signed_eval (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (α : Fin 4 → Bool × Bool)
    (p : Slots 4 0 → Plane) :
    receiverLocalAction D (receiverContact D g c j) Fin.elim0 α p =
      ∑ β : ReceiverLegs 4, planeLabelLoc D (fun _ : ReceiverLegs 4 => 4)
        (fun b k => (b k).1) (fun b => selectedPlaneDirections ∘ b)
        (fun b => receiverContact D g c j 4 0 b Fin.elim0) 4 β
        (labelOfColour D ∘ α)
        (fun i => jetLabelSign (labelOfColour D (α i)) •
          referenceWickAngularMomentum (p (.inl i))) := by
  exact q9OrdinaryLoc D (receiverContact D g c j) Fin.elim0 α p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
