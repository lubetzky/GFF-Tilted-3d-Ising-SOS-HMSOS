-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Preparation of a finite printed polynomial commutes with recentering -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem response_map_translatePrintedWord (x : Position) (P : TreeWords)
    (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response (P.map (translatePrintedWord x)) d R =
      P.response d (R.compLinearMap (fun _ => printedFieldTranslate x)) := by
  classical
  induction P with
  | nil => rfl
  | cons M P ih =>
    simp only [TreeWords.response, List.map_cons, List.sum_cons] at ih ⊢
    refine congrArg₂ (· + ·) ?_ ih
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      have he : (translatePrintedWord x (⟨d, M⟩ : WeightedWord)).1 = d := rfl
      simp only [dite_eq_left he, dite_true, MultilinearMap.compLinearMap_apply]
      rfl
    · have he : (translatePrintedWord x (⟨m, M⟩ : WeightedWord)).1 ≠ d := hm
      simp only [dite_eq_right he, dite_eq_right hm]

/-- Translate all original child fields before preparation, or translate
the prepared polynomial in the receiving multilinear test. This holds for
every ordered word of the actual finite child polynomial. -/
theorem printedPreparedPolynomial_translate_response (z : ℝ) (x : Position) (P : TreeWords)
    (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) d R =
      TreeWords.response ((P.flatMap (prepareWord z)).map (translatePrintedWord x)) d R := by
  rw [response_map_translatePrintedWord]
  induction P with
  | nil => rfl
  | cons M P ih =>
    simp only [List.map_cons, List.flatMap_cons, treeWords_response_append, ih]
    apply congrArg (· + _)
    obtain ⟨m, M⟩ := M
    by_cases hm : m = d
    · subst m
      exact prepareWord_translate_response z M R x
    · have h : (translatePrintedWord x (⟨m, M⟩ : WeightedWord)).1 ≠ d := hm
      rw [prepareWord_response_eq_zero_of_degree_ne _ _ _ h,
        prepareWord_response_eq_zero_of_degree_ne _ _ _ hm]

/-- Every degreewise multilinear response to a prepared polynomial
descends from a degreewise response to the original polynomial. This
allows a child replacement to pass through each ancestral preparation. -/
theorem printedPreparedPolynomial_response_congr (z : ℝ) {P Q : TreeWords}
    (h : ∀ (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ),
      P.response d R = Q.response d R)
    (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response (P.flatMap (prepareWord z)) d R = TreeWords.response (Q.flatMap (prepareWord z)) d R := by
  classical
  have hp (S : TreeWords) : TreeWords.response (S.flatMap (prepareWord z)) d R =
      rescaleEven z d * S.response d (remainderMultilinear d R) := by
    induction S with
    | nil => simp [TreeWords.response]
    | cons M S ih =>
      rw [List.flatMap_cons, treeWords_response_append, ih]
      obtain ⟨m, M⟩ := M
      by_cases hm : m = d
      · subst m
        rw [prepareWord_response_eq_remainderMultilinear]
        simp only [TreeWords.response, List.map_cons, List.sum_cons, dite_true]
        ring
      · rw [prepareWord_response_eq_zero_of_degree_ne _ _ _ hm, zero_add]
        simp [TreeWords.response, hm]
  rw [hp P, hp Q, h]

/-- The actual fresh word at a physical start and the translated word at
the origin have identical signed multilinear responses. The distinct
four onsite colors contribute the product of their four phases. -/
theorem printedFreshWord_translate_response (w : ℝ) (x : Position)
    (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (localWord w x).response d R =
      TreeWords.response ((localWord w 0).map (translatePrintedWord x)) d R := by
  classical
  by_cases hd : 1 = d
  · subst d
    simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, translatePrintedWord, dite_true]
    have he : (fun i : Fin 4 => printedFieldTranslate x (planeFieldAt (0, i))) =
        fun i => fermiPhase i x • planeFieldAt (x, i) := by
      funext i
      rw [printedFieldTranslate_at, zero_add]
    rw [he, R.map_smul_univ, fermiPhase_product, one_smul]
  · simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, translatePrintedWord, dite_eq_right hd]

/-- For the original inherited top tree on the prescribed zero-ratio
history, preparation at its physical placement equals the translated
preparation at the origin in every ordered multilinear test. -/
theorem printedPreparedTopChild_translate_response (a w z : ℝ)
    (τ : ShellTree 0) (p : τ.Positions 0) (x : Position) (d : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let s : ShellHistory 0 := fun _ => (w, 0)
    TreeWords.response ((τ.words a 0 s x p).flatMap (prepareWord z)) d R =
      TreeWords.response (((τ.words a 0 s 0 p).flatMap (prepareWord z)).map
        (translatePrintedWord x)) d R := by
  intro s
  obtain ⟨n, endpoints⟩ := τ
  have h := topChild_words_translate a w endpoints x p
  change (ShellTree.words a 0 s ⟨n, endpoints⟩ x p) =
    (ShellTree.words a 0 s ⟨n, endpoints⟩ 0 p).map (translatePrintedWord x) at h
  rw [h]
  exact printedPreparedPolynomial_translate_response z x _ d R

end TiltedIsing.Impl.Reference.GMT17Printed
