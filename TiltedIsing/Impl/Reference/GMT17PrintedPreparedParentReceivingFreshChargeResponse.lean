-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryAlternation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic

/-! # Alternating charge cancellation at the fresh onsite vertex -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem localWord_unbalancedComponent_response_eq_zero (w : ℝ) (x : Position)
    (d : ℕ) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (a : Fin (2 * (d + 1)) → Fin 4) (ha : ¬ InfraredBalancedLabels a) :
    (localWord w x).response d
      (R.toMultilinearMap.compLinearMap fun i => preparedParentChargeComponent (a i)) = 0 := by
  classical
  by_cases hd : 1 = d
  · subst d
    have hnot : ¬ Function.Injective a := by
      intro hi
      let π := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, rfl⟩)
      exact ha ((jetBalanced_comp jetQuarticWord π).mpr jetQuarticWord_balanced)
    obtain ⟨u, v, he, huv⟩ := Function.not_injective_iff.mp hnot
    let P (i : Fin 4) := preparedParentPhysicalCharge (a i) x
    have hP : R P = 0 := R.map_eq_zero_of_eq P (congrArg (fun b => preparedParentPhysicalCharge b x) he) huv
    have hc (i : Fin 4) : preparedParentChargeComponent (a i) (planeFieldAt (x, i)) =
        chartMajoranaInverseEntry i (a i) • P i := by
      simp only [preparedParentChargeComponent, planeFieldAt, Finsupp.linearCombination_single,
        one_smul, P]
    simp only [localWord, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, MultilinearMap.compLinearMap_apply, hc,
      AlternatingMap.coe_multilinearMap, R.map_smul_univ, hP, smul_zero, mul_zero]
  · simp [localWord, TreeWords.response, hd]

/-- A fresh onsite quartic can be replaced by its balanced charge
components on any alternating response at its actual physical start.
Each forbidden assignment repeats one of the onsite charge fields. -/
theorem printedFreshWord_alternatingResponse_eq_balanced (w : ℝ) (x : Position)
    (d : ℕ) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (localWord w x).response d R =
      (balancedChildPart (localWord w x)).response d R := by
  classical
  change (localWord w x).response d R.toMultilinearMap =
    (balancedChildPart (localWord w x)).response d R.toMultilinearMap
  rw [balancedChildPart_response (localWord w x) d R.toMultilinearMap,
    ordered_response_eq_all_charges (localWord w x) d R.toMultilinearMap]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
  exact localWord_unbalancedComponent_response_eq_zero w x d R a (by
    simpa [balancedAssignments] using ha)

/-- The complete signed parent selection sum permits the balanced
representative at a fresh child, with all other child fields fixed. -/
theorem printedFreshWord_parentResponse_eq_balanced {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ) (hC : ∀ g h, C g h = -C h g)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : Fin (2 * (d + 1)) → Momentum)
    (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField) (w : ℝ) (x : Position) :
    (localWord w x).response (degree i) (secondParentChildResponse C c p i F) =
      (balancedChildPart (localWord w x)).response (degree i)
        (secondParentChildResponse C c p i F) :=
  printedFreshWord_alternatingResponse_eq_balanced w x (degree i)
    (preparedParentAlternatingResponse C hC c p i F)

end TiltedIsing.Impl.Reference.GMT17Printed
