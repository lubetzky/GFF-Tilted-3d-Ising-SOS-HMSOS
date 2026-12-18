-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialColorSum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # The empty retained sector of a complete finite native order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_scalarPart_wedge_eq_zero
    {d k : ℕ} (hk : 0 < k) (v : Fin k → GeneratorSpace d) :
    grassmannScalarPart d (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
  rw [grassmannScalarPart_eq_augmentation]
  change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ k v) = (0 : ℂ)
  rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
    ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
  exact zero_pow hk.ne'

/-- A selected contraction with a surviving generator has zero vacuum
coordinate. This holds for every assignment, including coincident
positions and repeated field labels. -/
theorem vacuumPlanarSpatial_choice_scalar_eq_zero_of_pos
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace d)
    (hpos : 0 < firstTreeRoleCount role .external) :
    grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w v) = 0 := by
  simp only [finiteVolumeBBFChoicePolynomial, map_smul, vacuumPlanarSpatial_scalarPart_wedge_eq_zero hpos,
    smul_zero]

/-- The vacuum projection of a complete degree tuple keeps exactly
the empty retained selections. The actual color masks and covariances
of the surviving scalar terms are retained. -/
theorem vacuumPlanarSpatial_completeDegree_scalar_eq_vacuumSelections
    {r m d : ℕ} {X : Type*} [Fintype X] (C : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i))
    (c : (i : Fin (r+1)) → (Fin (f i) → JetLeg × X) → ℂ)
    (b w : JetLeg × X → Fin m) (v : JetLeg × X → GeneratorSpace d) :
    let slot := jetKernelOneStepInputEnum f
    let Y := (i : Fin (r+1)) → Fin (f i) → JetLeg × X
    let color (y : Y) := fun i j => decide ((y i j).1.1.val % 2 = 0)
    grassmannScalarPart d
      (∑ y : Y, (∏ i, c i (y i)) •
        finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily (fun i => List.ofFn (y i)))
          ((fun l : JetLeg × X => decide (l.1.1.val % 2 = 0)) ∘
            firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (b ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (w ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))
          (v ∘ firstTreeInputSlotLabel (fun i => List.ofFn (y i)))) =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i+1))},
        ∑ S : JetKernelOneStepSelections f e.val,
          ∑ k : (i : Fin (r+1)) → Fin (f i) → Bool,
            ∑ y : Y, if color y = k ∧ (∑ i, e.val i) = 0 then
              let coord := fun j => y (slot.symm j).1 (slot.symm j).2
              let role := jetKernelOneStepInputRole S (fun i j =>
                jetKernelOneStepColorRepresentative (k i j))
              if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
                (∏ i, c i (y i)) * grassmannScalarPart d
                  (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
                    (b ∘ coord) (w ∘ coord) (v ∘ coord))
              else 0
            else 0 := by
  classical
  intro slot Y color
  rw [vacuumPlanarSpatial_completeDegree_eq_colorSelections C f hf c b w v]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro y _
  let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (k i j))
  by_cases hy : color y = k
  · by_cases h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · by_cases h0 : (∑ i, e.val i) = 0
      · simp only [color, hy, h0, and_self, ite_true, role, slot, dite_eq_left h, map_smul, smul_eq_mul]
      · have hpos : 0 < firstTreeRoleCount role .external := by
          rw [jetKernelOneStepInputRole_external_count S]
          exact Nat.pos_of_ne_zero h0
        simp only [color, hy, h0, and_false, ite_true, ite_false, role, dite_eq_left h, map_smul,
          vacuumPlanarSpatial_choice_scalar_eq_zero_of_pos C _ role h _ _ _ hpos, smul_zero]
    · by_cases h0 : (∑ i, e.val i) = 0 <;>
        simp only [color, hy, h0, and_self, and_false, ite_true, ite_false, role,
          dite_eq_right h, map_zero]
  · simp only [color, hy, false_and, ite_false, map_zero]

end TiltedIsing.Impl.RG.Packet3

