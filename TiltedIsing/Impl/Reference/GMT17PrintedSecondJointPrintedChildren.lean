-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJointChildInduction
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-! # Instantiating the joint replacement with inherited printed children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def secondChildPointTestLinear {m : ℕ} (F : SecondChildPointWord m → ℂ) :
    SecondChildPointWords m →ₗ[ℂ] ℂ :=
  Finsupp.lift ℂ ℂ _ F

private theorem secondChildPointTestLinear_apply {m : ℕ} (F : SecondChildPointWord m → ℂ)
    (A : SecondChildPointWords m) :
    secondChildPointTestLinear F A = ∑ u ∈ A.support, A u * F u := rfl

private theorem secondChildPointTestLinear_single {m : ℕ} (F : SecondChildPointWord m → ℂ)
    (u : SecondChildPointWord m) (c : ℂ) :
    secondChildPointTestLinear F (Finsupp.single u c) = c * F u := by
  classical
  rw [secondChildPointTestLinear, Finsupp.lift_apply, Finsupp.sum_single_index]
  · rfl
  · exact zero_smul ℂ _

/-- Expand each same-degree grouped input as a finite linear combination
of ordered point words. Repeated words contribute their sum. -/
noncomputable def secondTreeWordsPointCoefficients (m : ℕ) (P : TreeWords) :
    SecondChildPointWords m := by
  classical
  exact (P.map fun M => if h : M.1 = m then
    let U : Fin (2 * (m + 1)) → PlaneField := h ▸ M.2.field
    ∑ w ∈ Fintype.piFinset (fun i => (U i).support),
      Finsupp.single w (M.2.weight * ∏ j, U j (w j))
    else 0).sum

private theorem secondTreeWordsPointCoefficients_response (m : ℕ) (P : TreeWords)
    (F : SecondChildPointWord m → ℂ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (hR : ∀ w, R (fun j => planeFieldAt (w j)) = F w) :
    secondChildPointTestLinear F (secondTreeWordsPointCoefficients m P) = P.response m R := by
  classical
  induction P with
  | nil => simp [secondTreeWordsPointCoefficients, TreeWords.response]
  | cons M P ih =>
    simp only [secondTreeWordsPointCoefficients, TreeWords.response, List.map_cons, List.sum_cons,
      map_add] at ih ⊢
    rw [ih]
    congr 1
    obtain ⟨n, M⟩ := M
    by_cases h : n = m
    · subst n
      simp only [dite_true, map_sum, secondChildPointTestLinear_single]
      rw [fieldMultilinear_eq_sum_at R M.field, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [hR]; ring
    · simp only [dite_eq_right h, map_zero]

/-- At a fixed top placement collect the prepared bare carry and the
ordered fast child terms, keeping the original endpoint anchor. -/
noncomputable def secondResolvedTopChildPointCoefficients (a z : ℝ) (m : ℕ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    SecondChildPointWords m :=
  let carry := if s = 0 then (endpoints 0).words a 0 else []
  let t := topPlacementEquiv endpoints p
  secondTreeWordsPointCoefficients m (carry.flatMap (prepareWord z)) +
    ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
      ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
        let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, c, t⟩
        let w := (topContourPlacementDatum endpoints U.2).1.val
        let δ := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
        let W := translateResolvedWord w δ
        ∑ j : Fin (secondRemainderTermCount m),
          Finsupp.single (secondRemainderTermWord m W j)
            (rescaleEven z m * (topPlacedCoefficient a U * (∏ i, fermiPhase (w i).2 δ)) *
              secondRemainderTermWeight m W j)

private theorem secondTreeWordsPointCoefficients_translated_hasSum {m : ℕ}
    (P : TreeWords) (F : SecondChildPointWord m → ℂ)
    (hF : ∀ u, Summable (translatedChildTerm F u)) :
    HasSum (fun x : Position => P.response m (secondChildTranslationMultilinear m F x))
      (secondChildPointTestLinear (fun u => ∑' y : Position, translatedChildTerm F u y)
        (secondTreeWordsPointCoefficients m P)) := by
  let C := secondTreeWordsPointCoefficients m P
  simp only [secondChildPointTestLinear_apply]
  exact (hasSum_sum (s := C.support) (fun u _ => (hF u).hasSum.mul_left (C u))).congr_fun
    fun x => (secondTreeWordsPointCoefficients_response m P
      (fun u => translatedChildTerm F u x) _ (fun u => secondChildTranslationMultilinear_at m F u x)).symm

private theorem prepareTreeWords_translate_response (z : ℝ) (P : TreeWords) (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (x : Position) :
    TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) m R =
      TreeWords.response (P.flatMap (prepareWord z)) m
        (R.compLinearMap (fun _ => printedFieldTranslate x)) := by
  classical
  induction P with
  | nil => rfl
  | cons M P ih =>
    simp only [List.map_cons, List.flatMap_cons, treeWords_response_append, ih]
    congr 1
    obtain ⟨n, M⟩ := M
    by_cases h : n = m
    · subst n
      exact prepareWord_translate_response z M R x
    · rw [prepareWord_response_eq_zero_of_degree_ne z _ m h,
        prepareWord_response_eq_zero_of_degree_ne z _ m h]

/-- The actual inherited child and its ordered resolution satisfy the
one-child hypothesis of the branching induction. The tested translation
of each word is summed with its original field phases. -/
theorem secondTopChildPointCoefficients_slice_eq {n s d : ℕ} {degree : Fin (n + 2) → ℕ}
    (a w z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let m := degree r
    let F := secondParentPointChildTest z r v q
    let A := secondTreeWordsPointCoefficients m
      ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p).flatMap (prepareWord z))
    let B := secondResolvedTopChildPointCoefficients a z m endpoints p
    (∑ j ∈ A.support, A j * ∑' y : Position, translatedChildTerm F j y) =
      ∑ j ∈ B.support, B j * ∑' y : Position, translatedChildTerm F j y := by
  classical
  intro m F A B
  let P := ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p
  let carry := if s = 0 then (endpoints 0).words a 0 else []
  let L := secondChildPointTestLinear (fun u => ∑' y : Position, translatedChildTerm F u y)
  have hs (u : SecondChildPointWord m) : Summable (translatedChildTerm F u) :=
    secondParentPointChildTest_translated_summable z hD hZ r v q u
  have hcarry : L (secondTreeWordsPointCoefficients m (carry.flatMap (prepareWord z))) =
      rescaleEven z m * carry.response m (secondTranslatedRemainderMultilinear m F) := by
    have H := secondTreeWordsPointCoefficients_translated_hasSum (carry.flatMap (prepareWord z)) F hs
    have H' := preparedTranslatedWords_response_hasSum_of_slices z m carry F hs
    refine H.unique (H'.congr_fun fun x => ?_)
    have h := prepareTreeWords_translate_response z carry m (secondChildTranslationMultilinear m F 0) x
    rw [secondChildTranslationMultilinear_comp] at h
    exact h.symm
  have H := secondTreeWordsPointCoefficients_translated_hasSum (P.flatMap (prepareWord z)) F hs
  have H' := topChild_parentPreparedTranslation_hasSum_resolved a w z hD hZ hz r v q endpoints p
  have he := H.unique (H'.congr_fun fun x => by
    change TreeWords.response (P.flatMap (prepareWord z)) m (secondChildTranslationMultilinear m F x) =
      TreeWords.response ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p).flatMap (prepareWord z))
        m (secondChildTranslationMultilinear m F 0)
    rw [topChild_words_translate a w endpoints x p]
    have h := prepareTreeWords_translate_response z P m (secondChildTranslationMultilinear m F 0) x
    rw [secondChildTranslationMultilinear_comp] at h
    exact h.symm)
  change L A = L B
  rw [he]
  simp only [B, secondResolvedTopChildPointCoefficients, map_add, map_sum]
  rw [hcarry]
  simp only [L, secondChildPointTestLinear_single, secondTranslatedRemainderResponse]
  rw [mul_add]
  apply congrArg (rescaleEven z m * carry.response m (secondTranslatedRemainderMultilinear m F) + ·)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual prepared words of a local or inherited child at its
printed anchor. Local quartic endpoints already carry the incoming divisor. -/
noncomputable def secondPrintedChildPointCoefficients (a w z : ℝ) (m : ℕ)
    (child : Unit ⊕ ShellTree 0) (p : secondPrintedChildPositions child) : SecondChildPointWords m :=
  match child, p with
  | .inl _, _ => secondTreeWordsPointCoefficients m (localWord w 0)
  | .inr τ, p => secondTreeWordsPointCoefficients m
      ((τ.words a 0 (fun _ => (w, 0)) 0 p).flatMap (prepareWord z))

/-- Resolve the inherited branches inside the parent at the same printed
anchors, with the unchanged local endpoint. -/
noncomputable def secondResolvedChildPointCoefficients (a w z : ℝ) (m : ℕ)
    (child : Unit ⊕ ShellTree 0) (p : secondPrintedChildPositions child) : SecondChildPointWords m :=
  match child, p with
  | .inl _, _ => secondTreeWordsPointCoefficients m (localWord w 0)
  | .inr ⟨_, endpoints⟩, p => secondResolvedTopChildPointCoefficients a z m endpoints p

/-- At fixed internal placements of a printed branching parent,
replace all inherited preparations by their ordered resolutions inside
the joint relative translation sum. The connected Pfaffian majorant is
`secondParentRelativeSymbol_norm_summable`; the finite word choices
remain at the prescribed child degrees. -/
theorem secondPrintedParent_jointChildTest_eq_resolved {n d : ℕ}
    (a w z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (degree : Fin (n + 2) → ℕ) (q : Probe 2 (2 * (d + 1)))
    (child : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (p : ∀ i, secondPrintedChildPositions (child i)) :
    secondParentJointChildTest z q
      (fun i => secondPrintedChildPointCoefficients a w z (degree i) (child i) (p i)) =
    secondParentJointChildTest z q
      (fun i => secondResolvedChildPointCoefficients a w z (degree i) (child i) (p i)) := by
  apply secondParentJointChildTest_eq_of_slices z hD hZ q
  intro r v
  have hs (c : Unit ⊕ ShellTree 0) (pc : secondPrintedChildPositions c) :
      let F := secondParentPointChildTest z r v q
      let A := secondPrintedChildPointCoefficients a w z (degree r) c pc
      let B := secondResolvedChildPointCoefficients a w z (degree r) c pc
      (∑ j ∈ A.support, A j * ∑' y : Position, translatedChildTerm F j y) =
        ∑ j ∈ B.support, B j * ∑' y : Position, translatedChildTerm F j y := by
    cases c with
    | inl u => rfl
    | inr τ =>
      obtain ⟨s, endpoints⟩ := τ
      exact secondTopChildPointCoefficients_slice_eq a w z hD hZ hz r v q endpoints pc
  exact hs (child r) (p r)

end TiltedIsing.Impl.Reference.GMT17Printed
