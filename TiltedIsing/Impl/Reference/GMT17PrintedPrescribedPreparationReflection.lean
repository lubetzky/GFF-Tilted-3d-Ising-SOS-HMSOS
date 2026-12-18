-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedLineReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Conjugate reflection of the printed receiving preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Reflect each argument of a multilinear test and conjugate its output.
The two conjugations preserve complex multilinearity. -/
@[expose] noncomputable def printedHorizontalResponse {n : ℕ}
    (R : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ where
  toFun F := star (R (printedHorizontalField ∘ F))
  map_update_add' F i x y := by
    classical
    have h (v : PlaneField) : printedHorizontalField ∘ Function.update F i v =
        Function.update (printedHorizontalField ∘ F) i (printedHorizontalField v) := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [h, h, h, map_add, R.map_update_add, star_add]
  map_update_smul' F i c x := by
    classical
    have h (v : PlaneField) : printedHorizontalField ∘ Function.update F i v =
        Function.update (printedHorizontalField ∘ F) i (printedHorizontalField v) := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [h, h, map_smulₛₗ, R.map_update_smul, smul_eq_mul, smul_eq_mul, star_mul,
      starRingEnd_apply, star_star, mul_comm]

/-- Reflection of a polynomial may be moved to its receiving test. -/
theorem printedHorizontalTreeWords_response (P : TreeWords) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response (P.map printedHorizontalWord) d R =
      star (P.response d (printedHorizontalResponse R)) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    simp only [TreeWords.response, List.map_cons, List.sum_cons, star_add] at ih ⊢
    rw [ih]
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      simp [printedHorizontalWord, printedHorizontalResponse, star_mul, mul_comm]
    · simp [printedHorizontalWord, hm]

private theorem printedHorizontalField_point (a : Leg) :
    printedHorizontalField (planeFieldAt a) =
      horizontalFieldSign a.2 • planeFieldAt (reflectY a.1, a.2) := by
  rcases a with ⟨x, γ⟩
  exact printedHorizontalField_at x γ

private def horizontalLeg (a : Leg) : Leg := (reflectY a.1, a.2)

private theorem horizontalQuadraticFields (w : Fin 2 → Leg) :
    (printedHorizontalField ∘ quadraticRemainderWord w) =
      fun i => horizontalFieldSign (w i).2 • quadraticRemainderWord (horizontalLeg ∘ w) i := by
  funext i
  fin_cases i
  · simpa [quadraticRemainderWord, horizontalLeg] using printedHorizontalField_at (w 0).1 (w 0).2
  · simpa [quadraticRemainderWord, horizontalLeg] using
      printedHorizontalField_quadraticRemainder (w 0).1 (w 1).1 (w 1).2

private theorem horizontalQuarticFields (w : Fin 4 → Leg) (p : Fin 3) :
    (printedHorizontalField ∘ quarticRemainderWords w p) =
      fun i => horizontalFieldSign (w i).2 • quarticRemainderWords (horizontalLeg ∘ w) p i := by
  funext i
  fin_cases p <;> fin_cases i <;>
    simp [quarticRemainderWords, horizontalLeg, printedHorizontalField_point, smul_sub]

private theorem horizontalRemainder_response (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    star ((remainderAt d 1 w).response d (printedHorizontalResponse R)) =
      (∏ i, horizontalFieldSign (w i).2) *
        (remainderAt d 1 (horizontalLeg ∘ w)).response d R := by
  classical
  rcases d with _ | _ | d
  · simp only [remainderAt, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, one_mul, printedHorizontalResponse, MultilinearMap.coe_mk, star_star]
    change R (printedHorizontalField ∘ quadraticRemainderWord w) = _
    rw [horizontalQuadraticFields, R.map_smul_univ, smul_eq_mul]
  · simp only [remainderAt, TreeWords.response, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, dite_true, one_mul, star_sum, Finset.mul_sum,
      printedHorizontalResponse, MultilinearMap.coe_mk, star_star]
    refine Finset.sum_congr rfl fun p _ => ?_
    change R (printedHorizontalField ∘ quarticRemainderWords w p) = _
    rw [horizontalQuarticFields, R.map_smul_univ, smul_eq_mul]
  · simp only [remainderAt, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, one_mul, printedHorizontalResponse, MultilinearMap.coe_mk, star_star]
    change R (fun i => printedHorizontalField (planeFieldAt (w i))) = _
    simp only [printedHorizontalField_point, R.map_smul_univ, smul_eq_mul, Function.comp_apply,
      horizontalLeg]

private theorem remainderMultilinear_horizontal (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    remainderMultilinear d (printedHorizontalResponse R) =
      printedHorizontalResponse (remainderMultilinear d R) := by
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro w
  change remainderMultilinear d (printedHorizontalResponse R) (fun i => planeFieldAt (w i)) =
    star (remainderMultilinear d R (fun i => printedHorizontalField (planeFieldAt (w i))))
  apply star_injective
  simp only [star_star, printedHorizontalField_point, MultilinearMap.map_smul_univ, smul_eq_mul]
  change _ = (∏ i, horizontalFieldSign (w i).2) *
    remainderMultilinear d R (fun i => planeFieldAt ((horizontalLeg ∘ w) i))
  rw [remainderMultilinear_at, remainderMultilinear_at]
  simpa only [remainderAt_response_eq_points, one_mul] using
    horizontalRemainder_response d w R

private theorem prepareWord_horizontal_response (z : ℝ) (M : WeightedWord) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (prepareWord z (printedHorizontalWord M)).response d R =
      star ((prepareWord z M).response d (printedHorizontalResponse R)) := by
  obtain ⟨m, M⟩ := M
  by_cases hm : m = d
  · subst m
    simp only [printedHorizontalWord]
    rw [prepareWord_response_eq_remainderMultilinear, prepareWord_response_eq_remainderMultilinear,
      remainderMultilinear_horizontal]
    change (rescaleEven z d * star M.weight) *
        remainderMultilinear d R (printedHorizontalField ∘ M.field) =
      star ((rescaleEven z d * M.weight) *
        star (remainderMultilinear d R (printedHorizontalField ∘ M.field)))
    simp [star_mul, rescaleEven, star_inv₀, star_pow, mul_left_comm, mul_comm]
  · rw [prepareWord_response_eq_zero_of_degree_ne _ _ _ hm,
      prepareWord_response_eq_zero_of_degree_ne _ _ _ hm, star_zero]

/-- Horizontal conjugate reflection commutes with the actual inherited
preparation in every receiving multilinear test. In the localized
degrees the pointwise remainders are reflected before contraction. -/
theorem printedPreparedPolynomial_horizontal_response (z : ℝ) (P : TreeWords) :
    TreeWords.ResponseEq ((P.map printedHorizontalWord).flatMap (prepareWord z))
      ((P.flatMap (prepareWord z)).map printedHorizontalWord) := by
  intro d R
  rw [printedHorizontalTreeWords_response]
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    simp only [List.map_cons, List.flatMap_cons, treeWords_response_append, star_add, ih,
      prepareWord_horizontal_response]

end TiltedIsing.Impl.Reference.GMT17Printed
