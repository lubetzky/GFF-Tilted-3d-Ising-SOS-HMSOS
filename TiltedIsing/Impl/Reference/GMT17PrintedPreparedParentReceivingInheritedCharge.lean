-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeBalance
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Charge balance through contractions of inherited printed children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private noncomputable def chargeResolvedWord (M : WeightedWord)
    (a : Fin (2 * (M.1 + 1)) → Fin 4) : WeightedWord :=
  ⟨M.1, ⟨M.2.weight, fun i => preparedParentChargeComponent (a i) (M.2.field i)⟩⟩

private noncomputable def balancedAssignments (d : ℕ) :
    Finset (Fin (2 * (d + 1)) → Fin 4) := by
  classical
  exact Finset.univ.filter InfraredBalancedLabels

/-- Resolve each ordered child word into its balanced charge assignments. -/
noncomputable def balancedChildPart (P : TreeWords) : TreeWords :=
  P.flatMap fun M => (balancedAssignments M.1).toList.map (chargeResolvedWord M)

private theorem balancedChildPart_response (P : TreeWords) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (balancedChildPart P).response d R =
      ∑ a ∈ balancedAssignments d,
        P.response d (R.compLinearMap fun i => preparedParentChargeComponent (a i)) := by
  classical
  induction P with
  | nil => simp [balancedChildPart, TreeWords.response]
  | cons M P ih =>
    simp only [balancedChildPart, List.flatMap_cons, treeWords_response_append] at ih ⊢
    rw [ih]
    simp only [TreeWords.response, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    congr 1
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      simp [List.map_map, Finset.sum_map_toList, Function.comp_def, chargeResolvedWord]
    · simp [List.map_map, Function.comp_def, chargeResolvedWord, hm]

private theorem ordered_response_eq_all_charges (P : TreeWords) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    P.response d R =
      ∑ a : Fin (2 * (d + 1)) → Fin 4,
        P.response d (R.compLinearMap fun i => preparedParentChargeComponent (a i)) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    simp only [TreeWords.response, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [← ih]
    congr 1
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      simp only [dite_true, MultilinearMap.compLinearMap_apply, ← Finset.mul_sum]
      have h := R.map_sum (fun i a => preparedParentChargeComponent a (M.field i))
      simpa only [preparedParentChargeComponent_sum] using congrArg (M.weight * ·) h
    · simp only [dite_eq_right hm, Finset.sum_const_zero]

private theorem balancedChildPart_responseEq {P : TreeWords} (hP : P.OrderedChargeBalanced) :
    P.ResponseEq (balancedChildPart P) := by
  classical
  intro d R
  rw [balancedChildPart_response, ordered_response_eq_all_charges P d R]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
  have ha' : ¬ InfraredBalancedLabels a := by simpa [balancedAssignments] using ha
  let U := R.compLinearMap (fun i => printedColorMap (fun _ γ => chartMajoranaEntry (a i) γ))
  have h : R.compLinearMap (fun i => preparedParentChargeComponent (a i)) =
      U.compLinearMap (fun i => printedColorMap (printedChargeRow (a i))) := by
    ext V
    simp only [U, MultilinearMap.compLinearMap_apply, chargeComponent_eq_comp_chargeRow,
      LinearMap.comp_apply]
  rw [h, hP d a ha']

private theorem printedContractSelection_zero_of_unbalanced {s d : ℕ} (j : ℕ) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (A : PlaneWickDatum (s + 1) d)
    (b : PlaneSlot A.degree → Fin 4) (hb : ∀ i, InfraredBalancedLabels (fun k => b ⟨i, k⟩))
    (F : PlaneSlot A.degree → PlaneField)
    (a : Fin (2 * (d + 1)) → Fin 4) (ha : ¬ InfraredBalancedLabels a)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    printedContractSelection (dressedLine j z) A.external
        (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i)))
        (fun u => preparedParentChargeComponent (b u) (F u)) = 0 := by
  rw [printedContractSelection_apply]
  let A₀ : PlaneWickDatum (s + 1) d := ⟨A.degree, A.external, fun _ => 0⟩
  change (if (planeInternalSlots A₀).isEmpty then 0 else
    planeExternalSign A₀ * planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst
      (planeInternalSlots A₀) (fun u => preparedParentChargeComponent (b u) (F u)) *
      R (fun i => printedColorMap (printedChargeRow (a i))
        (preparedParentChargeComponent (b (A.external i)) (F (A.external i))))) = 0
  split_ifs
  · rfl
  · by_cases he : b ∘ A.external = a
    · let black := fun u => (b u).val % 2 == 0
      have hfast : ((planeInternalSlots A₀).filter black).length ≠
          ((planeInternalSlots A₀).filter (fun u => !black u)).length := by
        intro hbal
        exact ha (he ▸ printedPrepared_retainedBalanced_of_childBalance A₀ b hb hbal.symm)
      have hz0 := preparedParentChargePfaffian_eq_zero_of_fastImbalance A₀ j (z : ℂ) hz b F hfast
      rw [show chartNativeFourierLine j (z : ℂ) = dressedLine j z from
        chartNativeFourierLine_eq_of_norm_lt_one j hz] at hz0
      rw [hz0, mul_zero, zero_mul]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      change b (A.external i) ≠ a i at hi
      have hfield :
          printedColorMap (printedChargeRow (a i))
            (preparedParentChargeComponent (b (A.external i)) (F (A.external i))) = 0 := by
        change ((printedColorMap (printedChargeRow (a i))).comp
          (preparedParentChargeComponent (b (A.external i)))) (F (A.external i)) = 0
        rw [chargeRow_comp_chargeComponent, ite_eq_right (Ne.symm hi), LinearMap.zero_apply]
      rw [R.map_coord_zero i hfield, mul_zero]

private theorem fast_balancedParts_response_eq_zero {s d : ℕ} (j : ℕ) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (a : Fin (2 * (d + 1)) → Fin 4) (ha : ¬ InfraredBalancedLabels a)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (contractFastChildren j z (fun i => balancedChildPart (P i))).response d
      (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i))) = 0 := by
  classical
  let Q (i : Fin (s + 1)) := balancedChildPart (P i)
  let T := R.compLinearMap (fun i => printedColorMap (printedChargeRow (a i)))
  have hsum : (contractFastChildren j z Q).response d T =
      ∑ k : ∀ i, Fin (Q i).length,
        (contractFastWords j z (fun i => (Q i).get (k i))).response d T := by
    simp only [contractFastChildren, TreeWords.response, list_sum_map_flatMap, Finset.sum_map_toList]
  change (contractFastChildren j z Q).response d T = 0
  rw [hsum]
  apply Finset.sum_eq_zero
  intro k _
  have H (i : Fin (s + 1)) :
      ∃ (M : WeightedWord) (b : Fin (2 * (M.1 + 1)) → Fin 4),
        InfraredBalancedLabels b ∧ (Q i).get (k i) = chargeResolvedWord M b := by
    have h : (Q i).get (k i) ∈ Q i := List.get_mem _ _
    obtain ⟨M, _, hM⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hM
    exact ⟨M, b, (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2, he.symm⟩
  choose M b hb he using H
  simp only [he, printedContractFastWords_response]
  rw [Finset.sum_eq_zero (fun e _ => ?_), mul_zero]
  exact printedContractSelection_zero_of_unbalanced j z hz
    (⟨fun i => (M i).1, e, fun _ => 0⟩ : PlaneWickDatum (s + 1) d)
    (fun u => b u.1 u.2) hb (fun u => (M u.1).2.field u.2) a ha R

/-- Contraction of ordered charge-balanced children preserves charge
cancellation before exterior projection in the complete printed output.
This applies to any arity and keeps the original signed Pfaffian. -/
theorem printedContractChildren_orderedChargeBalanced_of_children {s : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (hP : ∀ i, (P i).OrderedChargeBalanced) :
    (contractChildren j z P).OrderedChargeBalanced := by
  intro d a ha R
  let T := R.compLinearMap (fun i => printedColorMap (printedChargeRow (a i)))
  rw [printedContractChildren_response_congr j z (P := P)
    (Q := fun i => balancedChildPart (P i)) (fun i => balancedChildPart_responseEq (hP i)) d T]
  rw [contractChildren, treeWords_response_append,
    show (contractFastChildren j z (fun i => balancedChildPart (P i))).response d T = 0 from
      fast_balancedParts_response_eq_zero j z hz P a ha R, add_zero]
  split_ifs
  · exact (balancedChildPart_responseEq (hP 0) d T).symm.trans (hP 0 d a ha R)
  · simp [TreeWords.response]

end TiltedIsing.Impl.Reference.GMT17Printed
