-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeConservation
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeBalance
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargePreparation
import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Charge-resolved multilinear responses of the prepared words -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Vanishing of the ordered response in every unbalanced charge sector. -/
@[expose] def TreeWords.OrderedChargeBalanced (P : TreeWords) : Prop :=
  ∀ (d : ℕ) (a : Fin (2 * (d + 1)) → Fin 4), ¬ InfraredBalancedLabels a →
    ∀ (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ),
      P.response d (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i))) = 0

private theorem prepareWords_response (P : TreeWords) (z : ℝ) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response (P.flatMap (prepareWord z)) d R =
      rescaleEven z d * P.response d (remainderMultilinear d R) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    rw [List.flatMap_cons, treeWords_response_append, ih]
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      rw [prepareWord_response_eq_remainderMultilinear]
      simp only [TreeWords.response, List.map_cons, List.sum_cons, dite_true]
      ring
    · rw [prepareWord_response_eq_zero_of_degree_ne _ _ _ hm, zero_add]
      simp [TreeWords.response, hm]

/-- The printed finite differences and field rescaling preserve
ordered charge cancellation at a fixed placement in every degree. -/
theorem TreeWords.OrderedChargeBalanced.prepare {P : TreeWords} (hP : P.OrderedChargeBalanced)
    (z : ℝ) : TreeWords.OrderedChargeBalanced (P.flatMap (prepareWord z)) := by
  intro d a ha R
  rw [prepareWords_response, ← remainderMultilinear_colorMap, hP d a ha, mul_zero]

private theorem chargeComponent_eq_comp_chargeRow (a : Fin 4) :
    preparedParentChargeComponent a =
      (printedColorMap (fun _ γ => chartMajoranaEntry a γ)).comp
        (printedColorMap (printedChargeRow a)) := by
  classical
  refine Finsupp.basisSingleOne.ext fun v => ?_
  change preparedParentChargeComponent a (planeFieldAt v) =
    printedColorMap (fun _ γ => chartMajoranaEntry a γ)
      (printedColorMap (printedChargeRow a) (planeFieldAt v))
  rw [printedColorMap_at, Finset.sum_eq_single 0]
  · simp only [printedColorMap, planeFieldAt, Finsupp.linearCombination_single, one_smul,
      preparedParentChargeComponent, printedChargeRow, ite_true, map_smul,
      preparedParentPhysicalCharge]
  · intro b _ hb
    simp [printedChargeRow, hb]
  · simp

private theorem chargeRow_comp_chargeComponent (a b : Fin 4) :
    (printedColorMap (printedChargeRow a)).comp (preparedParentChargeComponent b) =
      if a = b then printedColorMap (printedChargeRow a) else 0 := by
  classical
  refine Finsupp.basisSingleOne.ext fun v => ?_
  have hrow (c : Fin 4) :
      printedColorMap (printedChargeRow a) (planeFieldAt (v.1, c)) =
        chartMajoranaInverseEntry c a • planeFieldAt (v.1, 0) := by
    rw [printedColorMap_at, Finset.sum_eq_single 0]
    · simp [printedChargeRow]
    · intro j _ hj
      simp [printedChargeRow, hj]
    · simp
  have hmat : (∑ c, chartMajoranaEntry b c * chartMajoranaInverseEntry c a) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) b a := by
    simpa only [Matrix.mul_apply, Matrix.of_apply] using
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A b a) chartMajoranaInverseEntry_mul.1
  change printedColorMap (printedChargeRow a) (preparedParentChargeComponent b (planeFieldAt v)) =
    (if a = b then printedColorMap (printedChargeRow a) else 0) (planeFieldAt v)
  have hcomponent : preparedParentChargeComponent b (planeFieldAt v) =
      chartMajoranaInverseEntry v.2 b • preparedParentPhysicalCharge b v.1 := by
    simp only [preparedParentChargeComponent, planeFieldAt, Finsupp.linearCombination_single,
      one_smul]
  rw [hcomponent, map_smul, preparedParentPhysicalCharge, map_sum]
  simp only [map_smul, hrow, smul_smul, ← Finset.sum_smul, hmat, Matrix.one_apply]
  by_cases h : a = b
  · subst b
    simpa only [ite_true, mul_one] using (hrow v.2).symm
  · simp [h, Ne.symm h]

end TiltedIsing.Impl.Reference.GMT17Printed
