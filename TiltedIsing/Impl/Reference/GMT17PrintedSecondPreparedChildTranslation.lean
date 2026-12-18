-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-! # Interchanging the printed preparation and one signed child translation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem fieldMultilinear_eq_sum_at {n : ℕ}
    (R : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ) (U : Fin n → PlaneField) :
    R U = ∑ u ∈ Fintype.piFinset (fun i => (U i).support),
      (∏ i, U i (u i)) * R (fun i => planeFieldAt (u i)) := by
  classical
  have h (i : Fin n) : U i = ∑ b ∈ (U i).support, U i b • planeFieldAt b := by
    simpa only [Finsupp.sum, planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using
      (Finsupp.sum_single (U i)).symm
  calc
    _ = R (fun i => ∑ b ∈ (U i).support, U i b • planeFieldAt b) := congrArg R (funext h)
    _ = _ := by rw [R.map_sum_finset]; simp only [R.map_smul_univ, smul_eq_mul]

private theorem remainderAt_response_eq_points (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (A : ℂ) (u : Fin (2 * (m + 1)) → Leg) :
    (remainderAt m A u).response m R =
      A * ∑ j : Fin (secondRemainderTermCount m), secondRemainderTermWeight m u j *
        R (fun b => planeFieldAt (secondRemainderTermWord m u j b)) := by
  classical
  rcases m with _ | _ | m
  · simpa only [remainderAt, TreeWords.response, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, dite_true] using
      congrArg (A * ·) (secondQuadraticRemainder_response_eq_resolved R u)
  · simp only [remainderAt, TreeWords.response, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, dite_true, ← Finset.mul_sum]
    exact congrArg (A * ·) (secondQuarticRemainder_response_eq_resolved R u)
  · simp only [remainderAt, TreeWords.response, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, dite_true, secondRemainderTermCount,
      secondRemainderTermWeight, secondRemainderTermWord, one_mul]
    change _ = A * ∑ _j : Fin 1, R (fun i => planeFieldAt (u i))
    rw [Fin.sum_univ_one]

/-- At one printed placement the finite preparation can be resolved under
any signed multilinear parent response. The original field coefficients
carry their phases through each projected term. -/
theorem prepareWord_response_eq_resolved_points (z : ℝ) {m : ℕ} (M : PlaneGroupedMonomial m)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) :
    (prepareWord z ⟨m, M⟩).response m R =
      (rescaleEven z m * M.weight) *
        ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support), (∏ i, M.field i (u i)) *
          ∑ j : Fin (secondRemainderTermCount m), secondRemainderTermWeight m u j *
            R (fun b => planeFieldAt (secondRemainderTermWord m u j b)) := by
  classical
  have hproj (u : Fin (2 * (m + 1)) → Leg) :
      (remainderAt m (rescaleEven z m * M.weight * ∏ i, M.field i (u i)) u).response m R =
        (rescaleEven z m * M.weight) * (∏ i, M.field i (u i)) *
          ∑ j : Fin (secondRemainderTermCount m), secondRemainderTermWeight m u j *
            R (fun b => planeFieldAt (secondRemainderTermWord m u j b)) :=
    remainderAt_response_eq_points _ _ _ _
  rcases m with _ | _ | m
  · have hprep : (prepareWord z ⟨0, M⟩).response 0 R =
        ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support),
          (remainderAt 0 (rescaleEven z 0 * M.weight * ∏ i, M.field i (u i)) u).response 0 R := by
      rw [prepareWord, TreeWords.response, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    rw [hprep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => (hproj u).trans (mul_assoc _ _ _)
  · have hprep : (prepareWord z ⟨1, M⟩).response 1 R =
        ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support),
          (remainderAt 1 (rescaleEven z 1 * M.weight * ∏ i, M.field i (u i)) u).response 1 R := by
      rw [prepareWord, TreeWords.response, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    rw [hprep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => (hproj u).trans (mul_assoc _ _ _)
  · simp only [prepareWord, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, secondRemainderTermCount, secondRemainderTermWeight,
      secondRemainderTermWord, one_mul]
    congr 1
    refine (fieldMultilinear_eq_sum_at R M.field).trans (Finset.sum_congr rfl fun u _ => ?_)
    change (∏ i, M.field i (u i)) * R (fun i => planeFieldAt (u i)) =
      (∏ i, M.field i (u i)) * ∑ _j : Fin 1, R (fun i => planeFieldAt (u i))
    rw [Fin.sum_univ_one]

/-- The multilinear point response to a common translation of one child.
The Fermi phases multiply the signed response before summation. -/
noncomputable def secondChildTranslationMultilinear (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ) (x : Position) :
    MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
  ((MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ)
    (fun u => MultilinearMap.mkPiRing ℂ _ (translatedChildTerm F u x))).compLinearMap
      (fun _ => (finsuppLequivDFinsupp ℂ).toLinearMap)

private theorem secondChildTranslationMultilinear_at (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ) (u : Fin (2 * (m + 1)) → Leg) (x : Position) :
    secondChildTranslationMultilinear m F x (fun i => planeFieldAt (u i)) =
      translatedChildTerm F u x := by
  change MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ
    (fun v => MultilinearMap.mkPiRing ℂ _ (translatedChildTerm F v x))
    (fun i => (Finsupp.single (u i) (1 : ℂ)).toDFinsupp) = _
  simp only [Finsupp.toDFinsupp_single, MultilinearMap.fromDFinsuppEquiv_single,
    MultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]

/-- Summing the signed parent response after the actual preparation of
one printed word gives its integrated multilinear response. The needed
summability is of the translated signed point responses. -/
theorem prepareWord_translated_response_hasSum_of_slices (z : ℝ) {m : ℕ} (M : PlaneGroupedMonomial m)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u, Summable (translatedChildTerm F u)) :
    HasSum (fun x : Position => (prepareWord z ⟨m, M⟩).response m (secondChildTranslationMultilinear m F x))
      (rescaleEven z m * M.weight * secondTranslatedRemainderMultilinear m F M.field) := by
  classical
  let I := Fintype.piFinset (fun i => (M.field i).support)
  let c : ℂ := rescaleEven z m * M.weight
  let weight (u : Fin (2 * (m + 1)) → Leg) := ∏ i, M.field i (u i)
  let S (u : Fin (2 * (m + 1)) → Leg) (j : Fin (secondRemainderTermCount m)) :=
    secondRemainderTermWeight m u j
  let T (u : Fin (2 * (m + 1)) → Leg) (j : Fin (secondRemainderTermCount m)) :=
    translatedChildTerm F (secondRemainderTermWord m u j)
  have hT (u : Fin (2 * (m + 1)) → Leg) :
      HasSum (fun x => ∑ j, S u j * T u j x) (secondTranslatedRemainderResponse m F u) :=
    hasSum_sum (s := Finset.univ) (fun j _ => (hF _).hasSum.mul_left (S u j))
  have h : HasSum (fun x => c * ∑ u ∈ I, weight u * ∑ j, S u j * T u j x)
      (c * ∑ u ∈ I, weight u * secondTranslatedRemainderResponse m F u) :=
    (hasSum_sum (s := I) (fun u _ => (hT u).mul_left (weight u))).mul_left c
  have hs : HasSum (fun x : Position =>
      (prepareWord z ⟨m, M⟩).response m (secondChildTranslationMultilinear m F x))
      (c * ∑ u ∈ I, weight u * secondTranslatedRemainderResponse m F u) := by
    refine h.congr_fun fun x => ?_
    rw [prepareWord_response_eq_resolved_points]
    simp only [secondChildTranslationMultilinear_at, I, c, weight, S, T]
  rw [fieldMultilinear_eq_sum_at (secondTranslatedRemainderMultilinear m F) M.field]
  simpa only [secondTranslatedRemainderMultilinear_at] using hs

/-- In a branching printed parent, the tested sum over one prepared
child's translation agrees with its alternating multilinear response
on the unprepared child fields and the incoming field divisor. -/
theorem prepareWord_parentTranslated_response_hasSum {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (r : Fin (s + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (M : PlaneGroupedMonomial (degree r)) :
    let m := degree r
    let F := secondParentPointChildTest z r v q
    HasSum (fun x : Position => (prepareWord z ⟨m, M⟩).response m (secondChildTranslationMultilinear m F x))
      (rescaleEven z m * M.weight * secondTranslatedRemainderMultilinear m F M.field) :=
  prepareWord_translated_response_hasSum_of_slices z M _ (secondParentPointChildTest_translated_summable z hD hZ r v q)

end TiltedIsing.Impl.Reference.GMT17Printed
