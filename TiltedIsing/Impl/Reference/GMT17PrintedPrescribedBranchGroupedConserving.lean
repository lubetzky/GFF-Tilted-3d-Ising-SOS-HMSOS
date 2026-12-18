-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPointPreparedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Conserving child substitution with grouped sibling fields -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem branch_response_hasSum {X : Type} {m : ℕ}
    (P : TreeWords)
    (R : X → MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (h : ∀ V, HasSum (fun x => R x V) (T V)) :
    HasSum (fun x => P.response m (R x)) (P.response m T) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    obtain ⟨k, M⟩ := M
    by_cases hk : k = m
    · subst k
      simpa only [TreeWords.response, List.map_cons, List.sum_cons, dite_true] using
        ((h M.field).mul_left M.weight).add ih
    · simpa only [TreeWords.response, List.map_cons, List.sum_cons, dite_eq_right hk, zero_add]
        using ih

private theorem branch_prepared_translate_response (z : ℝ) (W : TreeWords) (m : ℕ)
    (A : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) (x : Position) :
    TreeWords.response ((W.map (translatePrintedWord x)).flatMap (prepareWord z)) m A =
      TreeWords.response (W.flatMap (prepareWord z)) m (A.compLinearMap (fun _ => printedFieldTranslate x)) := by
  induction W with
  | nil => rfl
  | cons M W ih =>
    simp only [List.map_cons, List.flatMap_cons, treeWords_response_append, ih]
    obtain ⟨k, M⟩ := M
    congr 1
    by_cases hk : k = m
    · subst k
      exact prepareWord_translate_response z M A x
    · rw [prepareWord_response_eq_zero_of_degree_ne _ _ _ hk,
        prepareWord_response_eq_zero_of_degree_ne _ _ _ hk]

private theorem branch_point_translation {s d J : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) (x : Position) :
    let U (u : Fin (2 * (degree r + 1)) → Leg) :=
      secondParentInsertPointChild r (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) u
    let T (u : Fin (2 * (degree r + 1)) → Leg) :=
      ∑ e, parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (U u b)) e c k
    let A := secondParentChildResponse (dressedLine J z) c k r
      (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0)
    secondChildTranslationMultilinear (degree r) T x =
      A.compLinearMap (fun _ => printedFieldTranslate x) := by
  classical
  intro U T A
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  change secondChildTranslationMultilinear (degree r) T x (fun i => planeFieldAt (u i)) =
    A (fun i => printedFieldTranslate x (planeFieldAt (u i)))
  rw [secondChildTranslationMultilinear_at]
  simp only [printedFieldTranslate_at, A.map_smul_univ, smul_eq_mul, translatedChildTerm]
  congr 1
  simp only [T, U, A, secondParentChildResponse_apply, secondParentMultilinear_apply]
  apply congrArg (fun V : PlaneSlot degree → PlaneField =>
    ∑ e, parentOrderedSymbol (dressedLine J z) V e c k)
  funext b
  by_cases h : b.1 = r <;> simp [secondParentInsertPointChild, translateResolvedWord, h]

/-- At each fixed choice of sibling degrees and finitely supported fields,
the summed receiving translation gives a common response to two prepared
child series agreeing on the raw conserving symbols. -/
theorem printedBranchGroupedConserving_hasSum {s d j : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (r : Fin (s + 2))
    (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (j + 2))
    {I : Type} [Countable I] {w : I → ℝ} {P Q : Position → I → TreeWords} {N : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k) :
    let m := degree r
    let T (W : TreeWords) (x : Position) :=
      TreeWords.response ((W.map (translatePrintedWord x)).flatMap (prepareWord z)) m
        (secondParentChildResponse (dressedLine (j + 1) z) c k r
          (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0))
    (∀ W, Summable (T W)) ∧
    ∃ b : ℂ,
      HasSum (fun i => ∑' x, T (P 0 i) x) b ∧
      HasSum (fun i => ∑' x, T (Q 0 i) x) b := by
  classical
  intro m T
  let L := {b : PlaneSlot degree // b.1 ≠ r} → Leg
  let S : Finset L := Fintype.piFinset fun b => (V b).support
  let a (v : L) := ∏ b, V b (v b)
  let A (v : L) := secondParentChildResponse (dressedLine (j + 1) z) c k r
    (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0)
  let B := secondParentChildResponse (dressedLine (j + 1) z) c k r
    (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0)
  have hB : B = ∑ v ∈ S, a v • A v := by
    apply MultilinearMap.ext
    intro W
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact branchChildResponse_expand_rest z r V c k W
  have hv (v : L) : ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ,
      (∀ W : TreeWords, HasSum (fun x : Position =>
        TreeWords.response ((W.map (translatePrintedWord x)).flatMap (prepareWord z)) m (A v))
        (TreeWords.response (W.flatMap (prepareWord z)) m R)) ∧
      ∃ b : ℂ, HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) m R) b ∧
        HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) m R) b := by
    obtain ⟨R, hR, hEqR⟩ :=
      printedBranchPointPreparedFibre_hasSum_of_conserving z hz r v c k hk hP hQ hw Echart hEq
    refine ⟨R, fun W => ?_, hEqR⟩
    exact (branch_response_hasSum (W.flatMap (prepareWord z)) _ _ hR).congr_fun fun x => by
      rw [branch_point_translation, branch_prepared_translate_response]
  choose R hR b hP' hQ' using hv
  have ht (W : TreeWords) :
      HasSum (T W) (∑ v ∈ S, a v * TreeWords.response (W.flatMap (prepareWord z)) m (R v)) := by
    refine (hasSum_sum (s := S) (fun v _ => (hR v W).mul_left (a v))).congr_fun fun x => ?_
    change TreeWords.response ((W.map (translatePrintedWord x)).flatMap (prepareWord z)) m B = _
    rw [hB, branch_response_sum]
  exact ⟨fun W => (ht W).summable, ∑ v ∈ S, a v * b v,
    (hasSum_sum (s := S) (fun v _ => (hP' v).mul_left (a v))).congr_fun
      (fun i => (ht (P 0 i)).tsum_eq),
    (hasSum_sum (s := S) (fun v _ => (hQ' v).mul_left (a v))).congr_fun
      (fun i => (ht (Q 0 i)).tsum_eq)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
