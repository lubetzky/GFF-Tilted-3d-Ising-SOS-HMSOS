-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedCarryPoints
import Mathlib.Tactic

/-! # Evaluating finite printed input coefficients at their ordered point words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def secondChildCoefficientResponse {m : ℕ} (u : SecondChildPointWord m) :
    MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
  (MultilinearMap.mkPiRing ℂ _ (1 : ℂ)).compLinearMap (fun i => Finsupp.lapply (u i))

private theorem secondChildCoefficientResponse_apply {m : ℕ} (u : SecondChildPointWord m)
    (V : Fin (2 * (m + 1)) → PlaneField) :
    secondChildCoefficientResponse u V = ∏ i, V i (u i) := by
  simp only [secondChildCoefficientResponse, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, Finsupp.lapply_apply, smul_eq_mul, mul_one]

private theorem secondChildCoefficientResponse_at {m : ℕ} (u v : SecondChildPointWord m) :
    secondChildCoefficientResponse u (fun i => planeFieldAt (v i)) = if v = u then 1 else 0 := by
  classical
  rw [secondChildCoefficientResponse_apply]
  by_cases h : v = u
  · subst v
    simp only [planeFieldAt, Finsupp.single_eq_same, Finset.prod_const_one, ite_true]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ u i := by simpa only [funext_iff, not_forall] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.single_eq_of_ne hi.symm)

/-- At each degree the finite prepared child coefficient is the weight
of each grouped monomial times its point coefficients in all its slots.
This is the child coefficient collected by the signed finite parent
reassembly. -/
theorem secondTreeWordsPointCoefficients_apply (m : ℕ) (P : TreeWords)
    (u : SecondChildPointWord m) :
    secondTreeWordsPointCoefficients m P u =
      (P.map fun M => if h : M.1 = m then M.2.weight *
        ∏ i, (h ▸ M.2.field : Fin (2 * (m + 1)) → PlaneField) i (u i) else 0).sum := by
  classical
  rw [← secondChildPointTestLinear_indicator m u,
    secondTreeWordsPointCoefficients_response m P _
      (secondChildCoefficientResponse u) (secondChildCoefficientResponse_at u)]
  simp only [TreeWords.response, secondChildCoefficientResponse_apply]

/-- The coefficient of one printed field after translation receives
the Fermi phase of its color and reads the original field at the
inverse-translated point. -/
theorem printedFieldTranslate_apply (x : Position) (V : PlaneField) (u : Leg) :
    printedFieldTranslate x V u = fermiPhase u.2 x * V (u.1 - x, u.2) := by
  classical
  let L := (Finsupp.lapply u : PlaneField →ₗ[ℂ] ℂ).comp (printedFieldTranslate x)
  let R := fermiPhase u.2 x • (Finsupp.lapply (u.1 - x, u.2) : PlaneField →ₗ[ℂ] ℂ)
  have h : L = R := by
    apply (Finsupp.basisSingleOne (R := ℂ) (ι := Leg)).ext
    intro v
    change printedFieldTranslate x (planeFieldAt v) u =
      fermiPhase u.2 x * planeFieldAt v (u.1 - x, u.2)
    rw [printedFieldTranslate_at]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hv : v = (u.1 - x, u.2)
    · subst v
      simp only [sub_add_cancel, planeFieldAt, Finsupp.single_eq_same, mul_one]
    · have hn : (v.1 + x, v.2) ≠ u := by
        intro hh
        apply hv
        have hc := congrArg (fun y : Leg => y.2) hh
        have hp := congrArg (fun y : Leg => y.1) hh
        exact Prod.ext (eq_sub_of_add_eq hp) hc
      simp only [planeFieldAt, Finsupp.single_eq_of_ne hn.symm,
        Finsupp.single_eq_of_ne (Ne.symm hv), mul_zero]
  exact DFunLike.congr_fun h V

/-- Translation before the printed preparation agrees coefficientwise
with translating the prepared point polynomial and multiplying the
retained color phases. -/
theorem secondPreparedWordsPointCoefficients_translate_apply (z : ℝ) (P : TreeWords) (m : ℕ)
    (x : Position) (u : SecondChildPointWord m) :
    secondTreeWordsPointCoefficients m ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) u =
      (∏ i, fermiPhase (u i).2 x) * secondTreeWordsPointCoefficients m
        (P.flatMap (prepareWord z)) (translateResolvedWord u (-x)) := by
  classical
  let v := translateResolvedWord u (-x)
  let D : ℂ := ∏ i, fermiPhase (u i).2 x
  let R := secondChildCoefficientResponse u
  let Q := secondChildCoefficientResponse v
  have h (W : TreeWords) (a : SecondChildPointWord m) :
      secondTreeWordsPointCoefficients m W a = W.response m (secondChildCoefficientResponse a) := by
    rw [secondTreeWordsPointCoefficients_apply]
    simp only [TreeWords.response, secondChildCoefficientResponse_apply]
  rw [h, h, prepareTreeWords_translate_response]
  change TreeWords.response (P.flatMap (prepareWord z)) m
      (R.compLinearMap (fun _ => printedFieldTranslate x)) =
    D * TreeWords.response (P.flatMap (prepareWord z)) m Q
  have hPoint (W : Fin (2 * (m + 1)) → PlaneField) :
      R (fun i => printedFieldTranslate x (W i)) = D * Q W := by
    simp only [R, Q, secondChildCoefficientResponse_apply, printedFieldTranslate_apply,
      v, translateResolvedWord, ← sub_eq_add_neg, Finset.prod_mul_distrib, D]
  simp only [TreeWords.response, MultilinearMap.compLinearMap_apply, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro M _
  split_ifs
  · rw [hPoint]
    ring
  · exact (mul_zero D).symm

private theorem secondLocalWordPointCoefficients_four (w : ℝ) (x : Position) (u : SecondChildPointWord 1) :
    secondTreeWordsPointCoefficients 1 (localWord w x) u =
      if u = (fun i => (x, i)) then (w : ℂ) else 0 := by
  classical
  rw [secondTreeWordsPointCoefficients_apply]
  simp only [localWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dite_true, add_zero]
  by_cases h : u = fun i => (x, i)
  · subst u
    simp only [ite_true, planeFieldAt, Finsupp.single_eq_same, Finset.prod_const_one, mul_one]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ (x, i) := by simpa only [funext_iff, not_forall] using h
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    exact Finsupp.single_eq_of_ne hi

/-- The translated local quartic has the same coefficient as the
phase-transported normalized local child. Its four onsite phases
multiply to one. -/
theorem secondLocalWordPointCoefficients_translate_apply (w : ℝ) (m : ℕ)
    (x : Position) (u : SecondChildPointWord m) :
    secondTreeWordsPointCoefficients m (localWord w x) u =
      (∏ j, fermiPhase (u j).2 x) * secondTreeWordsPointCoefficients m
        (localWord w 0) (translateResolvedWord u (-x)) := by
  classical
  by_cases hm : m = 1
  · subst m
    rw [secondLocalWordPointCoefficients_four, secondLocalWordPointCoefficients_four]
    have h : translateResolvedWord u (-x) = (fun j => (0, j)) ↔ u = (fun j => (x, j)) := by
      constructor
      · intro he
        funext j
        have h₀ : (u j).1 + -x = 0 := congrArg (fun g : Leg => g.1) (congrFun he j)
        have h₁ := congrArg (fun g : Leg => g.2) (congrFun he j)
        exact Prod.ext (by
          have hp := eq_sub_of_add_eq h₀
          simpa using hp) h₁
      · rintro rfl
        funext j
        exact Prod.ext (add_neg_cancel _) rfl
    rw [if_congr h rfl rfl]
    split_ifs with he
    · rw [he, fermiPhase_product, one_mul]
    · exact (mul_zero _).symm
  · rw [secondTreeWordsPointCoefficients_apply, secondTreeWordsPointCoefficients_apply]
    simp only [localWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      dite_eq_right (Ne.symm hm), add_zero, mul_zero]

/-- Prescribing a relative translation of an actual printed child is
equivalent to inverse-translating the point argument of its prepared
polynomial at the child anchor, with the signed phase restored. -/
theorem secondPrintedChildPointCoefficients_placed_apply (a w z : ℝ) (m : ℕ)
    (c : Unit ⊕ ShellTree 0) (p : secondPrintedChildPositions c)
    (x : Position) (u : SecondChildPointWord m) :
    let W : TreeWords := match c, p with
      | .inl _, _ => localWord w x
      | .inr τ, p => (τ.words a 0 (fun _ => (w, 0)) x p).flatMap (prepareWord z)
    secondTreeWordsPointCoefficients m W u =
      (∏ j, fermiPhase (u j).2 x) * secondPrintedChildPointCoefficients a w z m c p
        (translateResolvedWord u (-x)) := by
  cases c with
  | inl unit => exact secondLocalWordPointCoefficients_translate_apply w m x u
  | inr τ =>
    obtain ⟨s, endpoints⟩ := τ
    change secondTreeWordsPointCoefficients m
      ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p).flatMap (prepareWord z)) u = _
    rw [topChild_words_translate a w endpoints x p]
    exact secondPreparedWordsPointCoefficients_translate_apply z _ m x u

end TiltedIsing.Impl.Reference.GMT17Printed
