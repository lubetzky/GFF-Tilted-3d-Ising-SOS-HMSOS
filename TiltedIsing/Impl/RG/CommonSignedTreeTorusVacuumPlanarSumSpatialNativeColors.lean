-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumColors
import Mathlib.Tactic

/-! # The fixed complete-degree native vacuum selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The actual scalar projection at one tuple of complete degrees
is the finite sum over the original balanced vacuum colours. Zero
retention removes the choice of a retained subset at each vertex. -/
theorem vacuumPlanarSpatial_completeDegree_scalar_eq_vacuumColors
    {r m d : ℕ} {X : Type*} [Fintype X] (C : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i))
    (c : (i : Fin (r+1)) → (Fin (f i) → JetLeg × X) → ℂ)
    (b w : JetLeg × X → Fin m) (v : JetLeg × X → GeneratorSpace d) :
    let slot := jetKernelOneStepInputEnum f
    let Y := (i : Fin (r+1)) → Fin (f i) → JetLeg × X
    let black (a : JetLeg × X) := decide (a.1.1.val % 2 = 0)
    grassmannScalarPart d
      (∑ y : Y, (∏ i, c i (y i)) •
        finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
          (black ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (b ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (w ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))) =
      ∑ k : VacuumPlanarSpatialVacuumColors f,
        ∑ y : Y, if (fun i j => black (y i j)) = k.val then
          let coord := fun j => y (slot.symm j).1 (slot.symm j).2
          let role := jetKernelOneStepInputRole (vacuumPlanarSpatialEmptySelection f)
            (fun i j => jetKernelOneStepColorRepresentative (k.val i j))
          (∏ i, c i (y i)) * grassmannScalarPart d
            (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f)
              role k.property (b ∘ coord) (w ∘ coord) (v ∘ coord))
        else 0 := by
  classical
  intro slot Y black
  let F (e : Fin (r+1) → ℕ) (S : JetKernelOneStepSelections f e)
      (k : (i : Fin (r+1)) → Fin (f i) → Bool) :=
    let role := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (k i j))
    fun (hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) =>
      ∑ y : Y, if (fun i j => black (y i j)) = k then
        let coord := fun j => y (slot.symm j).1 (slot.symm j).2
        (∏ i, c i (y i)) * grassmannScalarPart d
          (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f)
            role hb (b ∘ coord) (w ∘ coord) (v ∘ coord))
      else 0
  refine (vacuumPlanarSpatial_completeDegree_scalar_eq_vacuumSelections C f hf c b w v).trans ?_
  refine Eq.trans ?_ (vacuumPlanarSpatial_sum_vacuumColors f F)
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro k _
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (k i j))
  by_cases he : (∑ i, e.val i) = 0
  · simp only [he, and_true, ite_true]
    by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · rw [dite_eq_left hb]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : (fun i j => black (y i j)) = k
      · simp only [black, hy, ite_true, role, dite_eq_left hb, slot]
      · simp only [black, hy, ite_false]
    · rw [dite_eq_right hb]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : (fun i j => black (y i j)) = k
      · simp only [black, hy, ite_true, role, dite_eq_right hb]
      · simp only [black, hy, ite_false]
  · simp only [he, and_false, ite_false, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3

