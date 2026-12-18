-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PlaneDifferentiatedLeaf
import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Quadratic Taylor read of the prepared plane receiver -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem quadraticLeaf_taylor (D : AdaptedInfraredCutoffData) (U : VM 2 0)
    (d : Fin 2 → List (Fin 2)) (p : Slots 2 0 → Plane) (hp : ∑ i, p i = 0)
    (hm : ∀ i j, Integrable (fun x => ‖x i - x j‖ ^ 2) U.variation) :
    HasDerivAt (fun t : ℝ => receiverLeaf D U d (fun i => t • p i))
      (receiverLocal D d U p - receiverLeaf D U d 0) 0 := by
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  letI := complexMeasure_isFiniteMeasure_variation U
  by_cases hd : ordinaryJetOrder d = 0
  · let a : Fin 2 → Fin 4 := fun _ => jetBlackLabel 0
    let u : Fin 2 → ℝ × ℝ := fun i => referenceWickAngularMomentum (p (.inl i))
    have hpu : planeRetainedMomenta a u = p := by
      funext l
      cases l with
      | inl i =>
        simp [planeRetainedMomenta, a, u, referenceWickCenterMomentum_angular]
      | inr i => exact i.elim0
    have H := hasDerivAt_planeQuadraticLeafReadout_smul_zero D a u U
      (hpu.symm ▸ hp) (∑ i, momentumNorm (D.A (u i))) (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _)
      (fun i => Finset.single_le_sum (fun k _ => momentumNorm_nonneg (D.A (u k))) (Finset.mem_univ i)) hm
    rw [hpu] at H
    change HasDerivAt (fun t : ℝ => planeLeafSymbolTerm (r := 0) (f := fun _ => 2)
      (src := fun _ => 0) (v := 0) P hs U d (fun i => t • p i))
      (planeTrimLocal P hs d U p -
        planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs U d 0) 0
    simp only [planeLeafSymbolTerm_noDirs P hs d hd, planeTrimLocal,
      hd, Nat.reduceEqDiff, false_and, true_and, ite_false, if_true]
    have hZero : planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0)
        (v := 0) P hs U (0 : Slots 2 0 → Plane) = U Set.univ :=
      planeLeafReadout_zero_eq_mass P hs U
    rw [hZero, add_sub_cancel_left]
    exact H
  · have hd' : 0 < ordinaryJetOrder d := Nat.pos_of_ne_zero hd
    have H := hasDerivAt_planeDifferentiatedQuadraticLeaf P hs U d p hd'
    have hzero : receiverLeaf D U d 0 = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ [] := by
        by_contra! h
        exact hd (by simp [ordinaryJetOrder, h])
      unfold receiverLeaf planeLeafSymbolTerm
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · cases h : d i with
        | nil => exact (hi h).elim
        | cons a as =>
          change planeDerivFactor P hs 0 (a :: as) = 0
          simp [planeDerivFactor]
    rw [hzero, sub_zero]
    simpa only [receiverLocal, receiverLeaf, planeTrimLocal,
      hd, Nat.reduceEqDiff, false_and, true_and, ite_false] using H

/-- On a conserving ray, the quadratic local action is the value at zero
plus the derivative of the full alternating receiver action. -/
theorem routeB_receiverQuadratic_hasDerivAt (D : AdaptedInfraredCutoffData)
    (B : SelectedPlaneWords) (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane)
    (hp : ∑ i, p i = 0)
    (hm : ∀ (β : ReceiverLegs 2) i j,
      Integrable (fun x => ‖x i - x j‖ ^ 2) (B 2 0 β Fin.elim0).variation) :
    HasDerivAt (fun t : ℝ => receiverAction D B Fin.elim0 α (fun i => t • p i))
      (receiverLocalAction D B Fin.elim0 α p - receiverAction D B Fin.elim0 α 0) 0 := by
  unfold receiverAction receiverLocalAction receiverAlt
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  apply HasDerivAt.fun_sum
  intro π _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro β _
  apply HasDerivAt.const_mul
  apply quadraticLeaf_taylor D _ _ _
  · simpa only [← Function.comp_def] using
      (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin 0))) p).trans hp
  · exact hm β

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
