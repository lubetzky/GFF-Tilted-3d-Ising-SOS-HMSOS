-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Phased translation of actual placed printed trees at every depth -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The common translation commutes with the finite contracted child
polynomials on every ordered test. The word positions are reindexed
by their original list indices. -/
theorem printedContractChildren_translate_response {s : ℕ} (j : ℕ) (z : ℝ)
    (P : Fin (s + 1) → TreeWords) (x : Position) :
    (contractChildren j z (fun i => (P i).map (translatePrintedWord x))).ResponseEq
      ((contractChildren j z P).map (translatePrintedWord x)) := by
  classical
  intro d R
  rw [response_map_translatePrintedWord]
  simp only [contractChildren, treeWords_response_append]
  congr 1
  · split_ifs
    · exact response_map_translatePrintedWord x (P 0) d R
    · rfl
  let M (i : Fin (s + 1)) := (P i).map (translatePrintedWord x)
  let e := Equiv.piCongrRight fun i : Fin (s + 1) =>
    finCongr (List.length_map (f := translatePrintedWord x) (as := P i)).symm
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
    eval (contractFastChildren j z P) (R.compLinearMap (fun _ => printedFieldTranslate x))
  rw [h, h]
  symm
  apply Fintype.sum_equiv e
  intro k
  have he (i : Fin (s + 1)) : (M i).get (e k i) = translatePrintedWord x ((P i).get (k i)) := by
    simp only [M, List.get_eq_getElem, List.getElem_map]
    rfl
  simp only [he, eval]
  exact (printedContractFastWords_translate_response j z _ x R).symm

private theorem placedChildren_translate_response {s : ℕ} {P : Fin (s + 1) → Type}
    (j : ℕ) (z : ℝ) (y x : Position) (p : ChildPositions P)
    (child : ∀ i, Position → P i → TreeWords)
    (h : ∀ i y u, (child i (y + x) u).ResponseEq ((child i y u).map (translatePrintedWord x))) :
    (placedChildren j z (y + x) p child).ResponseEq
      ((placedChildren j z y p child).map (translatePrintedWord x)) := by
  let U (y : Position) : Fin (s + 1) → TreeWords :=
    Fin.cases (child 0 y p.1) (fun i => child i.succ (y + (p.2 i).1) (p.2 i).2)
  have hU (i : Fin (s + 1)) :
      (U (y + x) i).ResponseEq ((U y i).map (translatePrintedWord x)) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [U, Fin.cases_zero] using h 0 y p.1
    · simpa only [U, Fin.cases_succ, add_right_comm y] using h k.succ (y + (p.2 k).1) (p.2 k).2
  intro d R
  change (contractChildren j z (U (y + x))).response d R =
    TreeWords.response ((contractChildren j z (U y)).map (translatePrintedWord x)) d R
  exact (printedContractChildren_response_congr j z hU d R).trans
    (printedContractChildren_translate_response j z (U y) x d R)

private theorem prepared_translate_response_of_responseEq (z : ℝ) (x : Position) {P Q : TreeWords}
    (h : P.ResponseEq (Q.map (translatePrintedWord x))) :
    TreeWords.ResponseEq (P.flatMap (prepareWord z)) ((Q.flatMap (prepareWord z)).map (translatePrintedWord x)) :=
  fun d R => (printedPreparedPolynomial_response_congr z h d R).trans
    (printedPreparedPolynomial_translate_response z x Q d R)

private theorem bareEndpoint_translate_response (a : ℝ) (e : BareEndpoint) (y x : Position) :
    (e.words a (y + x)).ResponseEq ((e.words a y).map (translatePrintedWord x)) := by
  have he : e.words a (y + x) = (e.words a y).map (translatePrintedWord x) := by
    simp only [BareEndpoint.words, List.map_cons, List.map_nil, translatePrintedWord,
      printedFieldTranslate_bare]
    simp only [add_right_comm y]
  rw [he]
  exact fun _ _ => rfl

private theorem localWord_translate_response (w : ℝ) (y x : Position) :
    (localWord w (y + x)).ResponseEq ((localWord w y).map (translatePrintedWord x)) := by
  intro d R
  rw [response_map_translatePrintedWord]
  by_cases hd : 1 = d
  · subst d
    simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, MultilinearMap.compLinearMap_apply]
    have he : (fun i : Fin 4 => printedFieldTranslate x (planeFieldAt (y, i))) =
        fun i => fermiPhase i x • planeFieldAt (y + x, i) := by
      funext i
      exact printedFieldTranslate_at x (y, i)
    rw [he, R.map_smul_univ, fermiPhase_product, one_smul]
  · simp only [TreeWords.response, localWord, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_eq_right hd]

private theorem topTree_translate_response (a : ℝ) (s : ShellHistory 0) {n : ℕ}
    (endpoints : Fin (n + 1) → BareEndpoint) (p : ChildPositions (fun _ : Fin (n + 1) => Unit))
    (y x : Position) :
    (ShellTree.words a 0 s ⟨n, endpoints⟩ (y + x) p).ResponseEq
      ((ShellTree.words a 0 s ⟨n, endpoints⟩ y p).map (translatePrintedWord x)) := by
  let F (i : Fin (n + 1)) (t : Position) (_ : Unit) := (endpoints i).words a t
  have h := placedChildren_translate_response (P := fun _ : Fin (n + 1) => Unit)
    0 (s 0).2 y x p F (fun i t _ => bareEndpoint_translate_response a (endpoints i) t x)
  simpa only [ShellTree.words, F] using h

private theorem unaryTree_translate_response (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (τ : ShellTree j) (p : τ.Positions j) (y x : Position)
    (h : (τ.words a j (s ∘ Fin.castSucc) (y + x) p).ResponseEq
      ((τ.words a j (s ∘ Fin.castSucc) y p).map (translatePrintedWord x))) :
    (ShellTree.words a (j + 1) s (.inl τ) (y + x) p).ResponseEq
      ((ShellTree.words a (j + 1) s (.inl τ) y p).map (translatePrintedWord x)) := by
  let z := (s (Fin.last _)).2
  let W (v : Position) : TreeWords := (τ.words a j (s ∘ Fin.castSucc) v p).flatMap (prepareWord z)
  have hw : (W (y + x)).ResponseEq ((W y).map (translatePrintedWord x)) :=
    prepared_translate_response_of_responseEq z x h
  simp only [ShellTree.words]
  intro d R
  exact (printedContractChildren_response_congr (j + 1) z
      (P := fun _ : Fin 1 => W (y + x)) (Q := fun _ : Fin 1 => (W y).map (translatePrintedWord x))
      (fun _ => hw) d R).trans
    (printedContractChildren_translate_response (j + 1) z (fun _ : Fin 1 => W y) x d R)

private theorem branchingTree_translate_response (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    {n : ℕ} (children : Fin (n + 2) → Unit ⊕ ShellTree j)
    (p : ShellTree.Positions (j + 1) (.inr ⟨n, children⟩)) (y x : Position)
    (h : ∀ (τ : ShellTree j) (v : τ.Positions j) (u : Position),
      (τ.words a j (s ∘ Fin.castSucc) (u + x) v).ResponseEq
        ((τ.words a j (s ∘ Fin.castSucc) u v).map (translatePrintedWord x))) :
    (ShellTree.words a (j + 1) s (.inr ⟨n, children⟩) (y + x) p).ResponseEq
      ((ShellTree.words a (j + 1) s (.inr ⟨n, children⟩) y p).map (translatePrintedWord x)) := by
  let here := s (Fin.last _)
  let P (c : Unit ⊕ ShellTree j) : Type := match c with
    | .inl _ => Unit
    | .inr t => t.Positions j
  let child (c : Unit ⊕ ShellTree j) : Position → P c → TreeWords := match c with
    | .inl _ => fun u _ => localWord here.1 u
    | .inr t => fun u v => (t.words a j (s ∘ Fin.castSucc) u v).flatMap (prepareWord here.2)
  have hc (c : Unit ⊕ ShellTree j) (u : Position) (v : P c) :
      (child c (u + x) v).ResponseEq ((child c u v).map (translatePrintedWord x)) := by
    rcases c with _ | t
    · exact localWord_translate_response here.1 u x
    · exact prepared_translate_response_of_responseEq here.2 x (h t v u)
  have he (u : Position) :
      ShellTree.words a (j + 1) s (.inr ⟨n, children⟩) u p =
        placedChildren (P := fun i => P (children i)) (j + 1) here.2 u p
          (fun i => child (children i)) := by
    rw [ShellTree.words]
    congr 1
  rw [he, he]
  exact placedChildren_translate_response (P := fun i => P (children i)) (j + 1)
    here.2 y x p (fun i => child (children i)) (fun i => hc (children i))

/-- Recenter any original placed printed tree by translating every
retained field with its physical Fermi phase, on every ordered test.
This includes the unary carry and the full fast complement with the
original signed selection and factorial. -/
theorem printedTreeWords_translateFrom_response (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (p : τ.Positions j) (y x : Position) :
    (τ.words a j s (y + x) p).ResponseEq ((τ.words a j s y p).map (translatePrintedWord x)) := by
  induction j generalizing y with
  | zero =>
    obtain ⟨n, endpoints⟩ := τ
    exact topTree_translate_response a s endpoints p y x
  | succ j ih =>
    rcases τ with τ | ⟨n, children⟩
    · exact unaryTree_translate_response a j s τ p y x (ih (s ∘ Fin.castSucc) τ p y)
    · exact branchingTree_translate_response a j s children p y x (ih (s ∘ Fin.castSucc))

/-- The all-depth placed child translation after the actual printed
preparation, including the two-leg stencil and four-leg subtraction. -/
theorem printedPreparedTreeWords_translate_response (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (p : τ.Positions j) (x : Position) (z : ℝ)
    (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response ((τ.words a j s x p).flatMap (prepareWord z)) d R =
      TreeWords.response (((τ.words a j s 0 p).flatMap (prepareWord z)).map (translatePrintedWord x)) d R := by
  have h := printedTreeWords_translateFrom_response a j s τ p 0 x
  rw [zero_add] at h
  exact prepared_translate_response_of_responseEq z x h d R

end TiltedIsing.Impl.Reference.GMT17Printed
