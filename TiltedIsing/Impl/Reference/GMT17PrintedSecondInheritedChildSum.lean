-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # Signed translation sum of the actual inherited printed child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondChildTranslationMultilinear_comp (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ) (x : Position) :
    (secondChildTranslationMultilinear m F 0).compLinearMap (fun _ => printedFieldTranslate x) =
      secondChildTranslationMultilinear m F x := by
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  let R := secondChildTranslationMultilinear m F 0
  change R (fun i => printedFieldTranslate x (planeFieldAt (u i))) =
    secondChildTranslationMultilinear m F x (fun i => planeFieldAt (u i))
  have he : (fun i => printedFieldTranslate x (planeFieldAt (u i))) =
      fun i => fermiPhase (u i).2 x • planeFieldAt (translateResolvedWord u x i) := by
    funext i
    exact printedFieldTranslate_at x (u i)
  rw [he, R.map_smul_univ, smul_eq_mul]
  simp only [R, secondChildTranslationMultilinear_at, translatedChildTerm]
  have hφ (c : Fin 4) : fermiPhase c (0 : Position) = 1 := by simp [fermiPhase, positionCharacter]
  have h0 : translateResolvedWord (translateResolvedWord u x) 0 = translateResolvedWord u x := by
    funext i
    exact Prod.ext (add_zero _) rfl
  simp only [hφ, Finset.prod_const_one, h0, one_mul]

private theorem treeWords_response_append (m : ℕ) (P Q : TreeWords)
    (R : (Fin (2 * (m + 1)) → PlaneField) → ℂ) :
    (P ++ Q).response m R = P.response m R + Q.response m R := by
  classical
  simp only [TreeWords.response, List.map_append, List.sum_append]

private theorem prepareWord_response_eq_zero_of_degree_ne (z : ℝ) (M : WeightedWord) (m : ℕ)
    (hm : M.1 ≠ m) (R : (Fin (2 * (m + 1)) → PlaneField) → ℂ) :
    (prepareWord z M).response m R = 0 := by
  classical
  unfold TreeWords.response
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hv
  have h₁ : N.1 = M.1 := prepareWord_mem_degree hN
  rw [dite_eq_right (fun he => hm (h₁.symm.trans he))]

private theorem preparedTranslatedWords_response_hasSum_of_slices
    (z : ℝ) (m : ℕ) (P : TreeWords) (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u, Summable (translatedChildTerm F u)) :
    HasSum (fun x : Position =>
      TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) m (secondChildTranslationMultilinear m F 0))
      (rescaleEven z m * P.response m (secondTranslatedRemainderMultilinear m F)) := by
  classical
  induction P with
  | nil => simpa only [List.map_nil, List.flatMap_nil, TreeWords.response, List.sum_nil, mul_zero] using
      (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0)
  | cons M P ih =>
    let R := secondChildTranslationMultilinear m F 0
    let L := secondTranslatedRemainderMultilinear m F
    have hM : HasSum (fun x => (prepareWord z (translatePrintedWord x M)).response m R)
        (rescaleEven z m * TreeWords.response [M] m L) := by
      obtain ⟨n, M⟩ := M
      by_cases hn : n = m
      · subst n
        have h := prepareWord_translated_response_hasSum_of_slices z M F hF
        have hel :
            rescaleEven z m * TreeWords.response [⟨m, M⟩] m L = rescaleEven z m * M.weight * L M.field := by
          simp only [TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, dite_true, mul_assoc]
        rw [hel]
        refine h.congr_fun fun x => ?_
        rw [prepareWord_translate_response, secondChildTranslationMultilinear_comp]
      · have he (x : Position) :
            (prepareWord z (translatePrintedWord x ⟨n, M⟩)).response m R = 0 :=
          prepareWord_response_eq_zero_of_degree_ne z (translatePrintedWord x ⟨n, M⟩) m hn _
        have hel : TreeWords.response [⟨n, M⟩] m L = 0 := by
          simp only [TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, dite_eq_right hn, add_zero]
        rw [hel, mul_zero]
        exact (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun he
    have h := hM.add ih
    have hel : TreeWords.response (M :: P) m L =
        TreeWords.response [M] m L + TreeWords.response P m L :=
      treeWords_response_append m [M] P L
    have hresult := (congrArg (rescaleEven z m * ·) hel).trans
      (mul_add (rescaleEven z m) (TreeWords.response [M] m L) (TreeWords.response P m L))
    rw [hresult]
    refine h.congr_fun fun x => ?_
    simp only [List.map_cons, List.flatMap_cons, treeWords_response_append, R]

/-- The actual printed inherited child at each of its top placements,
after preparation, has the signed integrated response at a branching
parent. The response on the right uses the first endpoint at zero,
so the inherited branch can use the ordered averaging theorem.
There is no hypothesis on a series beyond the single guarded shell. -/
theorem topChild_parentPreparedTranslation_hasSum {n s d : ℕ} {degree : Fin (n + 2) → ℕ}
    (a w z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let m := degree r
    let F := secondParentPointChildTest z r v q
    let P (x : Position) := ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p
    HasSum (fun x : Position => TreeWords.response ((P x).flatMap (prepareWord z)) m (secondChildTranslationMultilinear m F 0))
      (rescaleEven z m * (P 0).response m (secondTranslatedRemainderMultilinear m F)) := by
  intro m F P
  have H := preparedTranslatedWords_response_hasSum_of_slices z m (P 0) F
    (secondParentPointChildTest_translated_summable z hD hZ r v q)
  refine H.congr_fun fun x => ?_
  rw [show P x = (P 0).map (translatePrintedWord x) from topChild_words_translate a w endpoints x p]

end TiltedIsing.Impl.Reference.GMT17Printed
