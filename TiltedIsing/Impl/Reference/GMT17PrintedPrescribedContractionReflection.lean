-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparationReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Reflection of the signed printed parent at arbitrary branch order -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Horizontal conjugate reflection commutes with the complete signed
printed contraction in every ordered multilinear test. The same
child-list indices select the original and reflected words. -/
theorem printedContractChildren_horizontal_response {s : ℕ} (j : ℕ) {z : ℝ} (hz : |z| < 1)
    (P : Fin (s + 1) → TreeWords) :
    (contractChildren j z (fun i => (P i).map printedHorizontalWord)).ResponseEq
      ((contractChildren j z P).map printedHorizontalWord) := by
  classical
  intro d R
  rw [printedHorizontalTreeWords_response]
  simp only [contractChildren, treeWords_response_append, star_add]
  congr 1
  · split_ifs
    · exact printedHorizontalTreeWords_response (P 0) d R
    · simp [TreeWords.response]
  let M (i : Fin (s + 1)) := (P i).map printedHorizontalWord
  let e := Equiv.piCongrRight fun i : Fin (s + 1) =>
    finCongr (List.length_map (f := printedHorizontalWord) (as := P i)).symm
  let eval (S : TreeWords) (T : MultilinearMap ℂ
      (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) : ℂ := S.response d T
  have h (Q : Fin (s + 1) → TreeWords) (T : MultilinearMap ℂ
      (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
      eval (contractFastChildren j z Q) T =
        ∑ k : ∀ i, Fin (Q i).length,
          eval (contractFastWords j z (fun i => (Q i).get (k i))) T := by
    change TreeWords.sumWords (contractFastChildren j z Q)
      (fun W => if h : W.1 = d then W.2.weight * T (h ▸ W.2.field) else 0) = _
    rw [contractFastChildren, TreeWords.sumWords_flatMap, Finset.sum_map_toList]
    rfl
  change eval (contractFastChildren j z M) R =
    star (eval (contractFastChildren j z P) (printedHorizontalResponse R))
  rw [h, h, star_sum]
  symm
  apply Fintype.sum_equiv e
  intro k
  have he (i : Fin (s + 1)) : (M i).get (e k i) = printedHorizontalWord ((P i).get (k i)) := by
    simp only [M, List.get_eq_getElem, List.getElem_map]
    rfl
  simp only [he, eval, printedHorizontalWord_contractFastWords j hz]
  exact (printedHorizontalTreeWords_response _ d R).symm

/-- The four distinct on-site Majorana colors have total horizontal
sign one. The prescribed local quartic is invariant on all ordered
tests after reflection of its site. -/
theorem printedLocalWord_horizontal_response (w : ℝ) (x : Position) :
    (localWord w (reflectY x)).ResponseEq ((localWord w x).map printedHorizontalWord) := by
  classical
  intro d R
  by_cases hd : 1 = d
  · subst d
    simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, printedHorizontalWord, dite_true, Complex.star_def,
      Complex.conj_ofReal]
    congr 1
    change R (fun i => planeFieldAt (reflectY x, i)) =
      R (fun i => printedHorizontalField (planeFieldAt (x, i)))
    simp only [printedHorizontalField_at, R.map_smul_univ, smul_eq_mul]
    have h : (∏ i : Fin 4, horizontalFieldSign i) = 1 := by
      norm_num [Fin.prod_univ_four, horizontalFieldSign]
    rw [h, one_mul]
  · simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, printedHorizontalWord, dite_eq_right hd]

end TiltedIsing.Impl.Reference.GMT17Printed
