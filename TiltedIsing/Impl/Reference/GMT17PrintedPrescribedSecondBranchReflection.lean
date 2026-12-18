-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchJointReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedLocalTreeReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedInheritedTopReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedContractionReflection
import Mathlib.Tactic

/-! # Complete reflection of positive-shell branches with top predecessors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The internal placement of a fresh or an inherited top child. -/
abbrev SecondBranchPositions (c : Unit ⊕ ShellTree 0) : Type :=
  match c with
  | .inl _ => Unit
  | .inr τ => τ.Positions 0

/-- Prepare one input of the first positive shell at its physical
anchor. Reflected inherited inputs use the conjugated Majorana fields
at the reflected anchor. -/
@[expose] noncomputable def secondBranchChild (a w₀ w z : ℝ) (reflected : Bool) :
    ∀ c, Position → SecondBranchPositions c → TreeWords
  | .inl _, x, _ => localWord w x
  | .inr τ, x, p =>
    (if reflected then (τ.words a 0 (fun _ => (w₀, 0)) (reflectY x) p).map printedHorizontalWord
      else τ.words a 0 (fun _ => (w₀, 0)) x p).flatMap (prepareWord z)

private theorem horizontalWords_map_translate (P : TreeWords) (x : Position) :
    (P.map (translatePrintedWord (reflectY x))).map printedHorizontalWord =
      (P.map printedHorizontalWord).map (translatePrintedWord x) := by
  simp only [List.map_map]
  congr 1
  funext M
  obtain ⟨m, M⟩ := M
  simp only [Function.comp_apply, printedHorizontalWord, translatePrintedWord]
  have he : (printedHorizontalField ∘ fun i => printedFieldTranslate (reflectY x) (M.field i)) =
      (fun i => printedFieldTranslate x (printedHorizontalField (M.field i))) := by
    funext i
    change printedHorizontalField (printedFieldTranslate (reflectY x) (M.field i)) = _
    rw [horizontalField_translate, show reflectY (reflectY x) = x by simp [reflectY]]
  exact congrArg (fun f => (⟨m, ⟨star M.weight, f⟩⟩ : WeightedWord)) he

private theorem secondBranchChild_translate (a w₀ w z : ℝ) (b : Bool)
    (c : Unit ⊕ ShellTree 0) (x y : Position) (p : SecondBranchPositions c) :
    (secondBranchChild a w₀ w z b c (x + y) p).ResponseEq
      ((secondBranchChild a w₀ w z b c x p).map (translatePrintedWord y)) := by
  rcases c with _ | τ
  · exact localWord_translate_response w x y
  cases b
  · exact prepared_translate_response_of_responseEq z y
      (printedTreeWords_translateFrom_response a 0 (fun _ => (w₀, 0)) τ p x y)
  · let W (u : Position) := τ.words a 0 (fun _ => (w₀, 0)) u p
    have ht : (W (reflectY (x + y))).ResponseEq ((W (reflectY x)).map (translatePrintedWord (reflectY y))) := by
      rw [reflectY_add]
      exact printedTreeWords_translateFrom_response a 0 (fun _ => (w₀, 0)) τ p (reflectY x) (reflectY y)
    have hm : TreeWords.ResponseEq ((W (reflectY (x + y))).map printedHorizontalWord)
        (((W (reflectY x)).map printedHorizontalWord).map (translatePrintedWord y)) := by
      rw [← horizontalWords_map_translate]
      intro m R
      simp only [printedHorizontalTreeWords_response]
      exact congrArg star (ht m (printedHorizontalResponse R))
    exact prepared_translate_response_of_responseEq z y hm

private theorem secondBranchChild_cast (a w₀ w z : ℝ) (b : Bool)
    {c c' : Unit ⊕ ShellTree 0} (h : c = c') (x : Position) (p : SecondBranchPositions c) :
    secondBranchChild a w₀ w z b c x p =
      secondBranchChild a w₀ w z b c' x ((Equiv.cast (congrArg SecondBranchPositions h)) p) := by
  subst c'
  rfl

private theorem secondBranchChild_local_eq (a w₀ w z : ℝ) (b b' : Bool)
    {c : Unit ⊕ ShellTree 0} {u : Unit} (h : c = .inl u) :
    secondBranchChild a w₀ w z b c = secondBranchChild a w₀ w z b' c := by
  subst c
  rfl

private noncomputable def secondChildWeight :
    ∀ c, SecondBranchPositions c → ℝ
  | .inl _, _ => 1
  | .inr τ, p => τ.placementWeight 0 p

private def secondChildCap : Unit ⊕ ShellTree 0 → ℕ
  | .inl _ => 2
  | .inr τ => τ.valenceCap 0

private theorem secondBranchChild_control (a w₀ w z : ℝ) (b : Bool)
    (c : Unit ⊕ ShellTree 0) :
    PlacedWordControl (secondChildWeight c) (secondBranchChild a w₀ w z b c) (secondChildCap c) := by
  rcases c with _ | τ
  · exact local_control w
  have h := τ.words_placedWordControl a 0 (fun _ => (w₀, 0))
    (fun _ => by norm_num) (fun i k _ => by norm_num)
  cases b
  · exact h.prepare z
  · exact h.horizontal.prepare z

/-- Through the complete signed branch at the first positive shell,
each reflected inherited top polynomial can be replaced in turn by
the original polynomial. Each replacement includes its translation
fibre, with an arbitrary sibling chosen as the anchor. -/
private theorem printedSecondBranch_reflectedInputs_hasSum {n d : ℕ}
    (a w₀ w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (cs : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (q : Probe 2 (2 * (d + 1))) :
    let P (i : Fin (n + 2)) := SecondBranchPositions (cs i)
    let F (S : Finset (Fin (n + 2))) (i : Fin (n + 2)) :=
      secondBranchChild a w₀ w z (decide (i ∈ S)) (cs i)
    ∀ S : Finset (Fin (n + 2)), ∃ v : ℂ,
      HasSum (fun p : ChildPositions P => torusPairing q
        ((placedChildren (P := P) 1 z 0 p (F S)).symbol d q.color)) v ∧
      HasSum (fun p : ChildPositions P => torusPairing q
        ((placedChildren (P := P) 1 z 0 p (F ∅)).symbol d q.color)) v := by
  classical
  intro P F S
  have hct (i : Fin (n + 2)) : Countable (P i) := by
    change Countable (SecondBranchPositions (cs i))
    cases cs i with
    | inl => infer_instance
    | inr τ => exact τ.countable_positions 0
  haveI : Countable (ChildPositions P) := countable_childPositions hct
  let wP (i : Fin (n + 2)) := secondChildWeight (cs i)
  let N (i : Fin (n + 2)) := secondChildCap (cs i)
  have hw : Summable (fun p : ChildPositions P => ((childPlacementWeight wP p) ^ 4)⁻¹) := by
    apply childPlacementWeight_summable_inv_pow
    · intro i
      change Summable (fun p : SecondBranchPositions (cs i) => ((secondChildWeight (cs i) p) ^ 4)⁻¹)
      cases cs i
      · exact (hasSum_fintype _).summable
      · exact ShellTree.summable_placementWeight_inv_pow 0 _
    · intro i p
      exact zero_le_one.trans ((secondBranchChild_control a w₀ w z false (cs i)).weight_ge_one p)
  have hF (U : Finset (Fin (n + 2))) (i : Fin (n + 2)) : PlacedWordControl (wP i) (F U i) (N i) :=
    secondBranchChild_control a w₀ w z _ _
  have hCov (U : Finset (Fin (n + 2))) (i : Fin (n + 2)) (x y : Position) (p : P i) :
      (F U i (x + y) p).ResponseEq ((F U i x p).map (translatePrintedWord y)) :=
    secondBranchChild_translate a w₀ w z _ _ x y p
  let Test (U : Finset (Fin (n + 2))) (p : ChildPositions P) :=
    torusPairing q ((placedChildren 1 z 0 p (F U)).symbol d q.color)
  change ∃ v, HasSum (Test S) v ∧ HasSum (Test ∅) v
  induction S using Finset.induction_on with
  | empty =>
    have hs : Summable (Test ∅) :=
      (printedPreparedBranch_summable_of_placedControl wP (F ∅) N hD hZ (hF ∅) hw q).of_norm
    exact ⟨_, hs.hasSum, hs.hasSum⟩
  | @insert r S hr ih =>
    obtain ⟨v, hS, h0⟩ := ih
    have hOther (i : Fin (n + 2)) (hi : i ≠ r) : F (insert r S) i = F S i := by
      simp only [F, Finset.mem_insert, hi, false_or]
    have hchild (c : Unit ⊕ ShellTree 0) (h : cs r = c) :
        ∃ v', HasSum (Test (insert r S)) v' ∧ HasSum (Test S) v' := by
      rcases c with _ | ⟨k, es⟩
      · have hEq : F (insert r S) = F S := by
          funext i
          by_cases hi : i = r
          · subst i
            exact secondBranchChild_local_eq a w₀ w z _ _ h
          · exact hOther i hi
        have ht : Test (insert r S) = Test S := by simp only [Test, hEq]
        exact ⟨v, ht.symm ▸ hS, hS⟩
      · let E : P r ≃ ShellTree.Positions 0 ⟨k, es⟩ :=
          Equiv.cast (congrArg SecondBranchPositions h)
        refine printedPreparedBranch_horizontal_topChild_hasSum wP N (by omega) z hz hD hZ q r
          (F (insert r S)) (F S) (hF _) (hF _) (hCov _) (hCov _) hw a w₀ es E hOther ?_ ?_
        · intro x p
          have hb : decide (r ∈ insert r S) = true := by simp
          simp only [F, hb]
          exact secondBranchChild_cast a w₀ w z _ h x p
        · intro x p
          have hb : decide (r ∈ S) = false := by simp [hr]
          simp only [F, hb]
          exact secondBranchChild_cast a w₀ w z _ h x p
    obtain ⟨v', hR, hS'⟩ := hchild (cs r) rfl
    exact ⟨v, hS'.unique hS ▸ hR, h0⟩

private theorem secondBranchWord_reflected_response (a w₀ w z : ℝ)
    (c : Unit ⊕ ShellTree 0) (x : Position) (p : SecondBranchPositions c) :
    (secondBranchChild a w₀ w z true c (reflectY x) p).ResponseEq
      ((secondBranchChild a w₀ w z false c x p).map printedHorizontalWord) := by
  rcases c with _ | τ
  · exact printedLocalWord_horizontal_response w x
  · let W (u : Position) := τ.words a 0 (fun _ => (w₀, 0)) u p
    change TreeWords.ResponseEq (((W (reflectY (reflectY x))).map printedHorizontalWord).flatMap
      (prepareWord z)) (((W x).flatMap (prepareWord z)).map printedHorizontalWord)
    rw [show reflectY (reflectY x) = x by simp [reflectY]]
    exact printedPreparedPolynomial_horizontal_response z _

private theorem secondBranch_placedReflection_response {n : ℕ}
    (a w₀ w z : ℝ) (hz : |z| < 1)
    (cs : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (p : ChildPositions (fun i => SecondBranchPositions (cs i))) :
    let P (i : Fin (n + 2)) := SecondBranchPositions (cs i)
    let e := horizontalChildPositions (P := P) (fun i => Equiv.refl (P i))
    let F (b : Bool) (i : Fin (n + 2)) := secondBranchChild a w₀ w z b (cs i)
    (placedChildren 1 z 0 (e p) (F true)).ResponseEq
      ((placedChildren 1 z 0 p (F false)).map printedHorizontalWord) := by
  intro P e F
  let W : Fin (n + 2) → TreeWords := Fin.cases (motive := fun _ => TreeWords)
    (F false 0 0 p.1) (fun k => F false k.succ (0 + (p.2 k).1) (p.2 k).2)
  let Q : Fin (n + 2) → TreeWords := Fin.cases (motive := fun _ => TreeWords)
    (F true 0 0 (e p).1) (fun k => F true k.succ (0 + ((e p).2 k).1) ((e p).2 k).2)
  have h (i : Fin (n + 2)) : (Q i).ResponseEq ((W i).map printedHorizontalWord) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact secondBranchWord_reflected_response a w₀ w z (cs 0) 0 p.1
    · change (F true k.succ (0 + reflectY (p.2 k).1) (p.2 k).2).ResponseEq
        ((F false k.succ (0 + (p.2 k).1) (p.2 k).2).map printedHorizontalWord)
      simpa only [F, zero_add] using
        secondBranchWord_reflected_response a w₀ w z (cs k.succ) (p.2 k).1 (p.2 k).2
  intro d R
  change (contractChildren 1 z Q).response d R =
    TreeWords.response ((contractChildren 1 z W).map printedHorizontalWord) d R
  exact (printedContractChildren_response_congr 1 z h d R).trans
    (printedContractChildren_horizontal_response 1 hz W d R)

/-- Reflection of the signed joint placement sum at the first positive
branch, with fresh local and inherited top children in their original
slots. The proof uses one child-translation substitution at a time. -/
theorem printedSecondBranchPlacements_horizontal {n d : ℕ} (a w₀ w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (cs : Fin (n + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 (2 * (d + 1))) :
    let P (i : Fin (n + 2)) := SecondBranchPositions (cs i)
    let F (i : Fin (n + 2)) := secondBranchChild a w₀ w z false (cs i)
    let q' := printedHorizontalProbe q
    (∑' p : ChildPositions P, torusPairing q' ((placedChildren 1 z 0 p F).symbol d q'.color)) =
      (∏ i, horizontalFieldSign (q.color i)) *
        star (∑' p : ChildPositions P, torusPairing q ((placedChildren 1 z 0 p F).symbol d q.color)) := by
  classical
  intro P F q'
  let e := horizontalChildPositions (P := P) (fun i => Equiv.refl (P i))
  let c := ∏ i, horizontalFieldSign (q.color i)
  let W (p : ChildPositions P) := placedChildren 1 z 0 p F
  let f (p : ChildPositions P) := torusPairing q ((W p).symbol d q.color)
  let g (p : ChildPositions P) := torusPairing q' ((W p).symbol d q'.color)
  let g' (p : ChildPositions P) := torusPairing q'
    ((placedChildren (P := P) 1 z 0 p (fun i => secondBranchChild a w₀ w z true (cs i))).symbol d q'.color)
  have hz' : |z| < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hg (p : ChildPositions P) : g' (e p) = c * star (f p) := by
    have H := secondBranch_placedReflection_response a w₀ w z hz' cs p
    have hb : g' (e p) = torusPairing q' (TreeWords.symbol ((W p).map printedHorizontalWord) d q'.color) :=
      H.torusPairing_eq (d := d) q'
    have hc : torusPairing q' (TreeWords.symbol ((W p).map printedHorizontalWord) d q'.color) =
        c * star (f p) := by
      rw [show q'.color = q.color from printedHorizontalProbe_color q]
      exact printedHorizontalTreeWords_torusPairing q (W p)
    exact hb.trans hc
  obtain ⟨L, hL, hR⟩ := printedSecondBranch_reflectedInputs_hasSum a w₀ w z hz hD hZ cs q' Finset.univ
  have hG' : HasSum g' L := by
    simpa only [g', Finset.mem_univ, decide_true] using hL
  have hG : HasSum g L := by
    simpa only [g, W, F, Finset.notMem_empty, decide_false] using hR
  obtain ⟨M, _, hM⟩ := printedSecondBranch_reflectedInputs_hasSum a w₀ w z hz hD hZ cs q ∅
  have hf : HasSum f M := by
    simpa only [f, W, F, Finset.notMem_empty, decide_false] using hM
  have hg' : HasSum g' (c * star M) := e.hasSum_iff.mp ((hf.star.mul_left c).congr_fun hg)
  exact hG.tsum_eq.trans ((hG'.unique hg').trans (congrArg (fun u => c * star u) hf.tsum_eq.symm))

end TiltedIsing.Impl.Reference.GMT17Printed
