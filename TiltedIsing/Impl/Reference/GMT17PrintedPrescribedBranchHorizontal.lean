-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingPlacements
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingPlacements
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedSecondBranchReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedLocalTreeReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedConservingTreeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import Mathlib.Tactic

/-! # Horizontal reflection of mixed inherited branch placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Reflection of the raw placement series on the active conserving
tuples. Preparing an inherited child uses this equality after summation. -/
@[expose] def ShellTree.HorizontalConserving (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) : Prop :=
  ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
    let k := torusConservingMomenta c p
    (∀ i, k i ∈ allowedModes (j + 1)) →
    (∑' p : τ.Positions j, TreeWords.symbol
      ((τ.words a j s 0 p).map printedHorizontalWord) d c k) =
    ∑' p : τ.Positions j, (τ.words a j s 0 p).symbol d c k

/-- The inherited raw words at an anchor, with optional horizontal reflection. -/
@[expose] noncomputable def branchRawWords (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (b : Bool) (x : Position) (p : τ.Positions j) : TreeWords :=
  if b then (τ.words a j s (reflectY x) p).map printedHorizontalWord
  else τ.words a j s x p

private theorem branchRawWords_translate (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (b : Bool) (x y : Position) (p : τ.Positions j) :
    (branchRawWords a j s τ b (x + y) p).ResponseEq
      ((branchRawWords a j s τ b x p).map (translatePrintedWord y)) := by
  cases b
  · exact printedTreeWords_translateFrom_response a j s τ p x y
  · have ht := printedTreeWords_translateFrom_response a j s τ p (reflectY x) (reflectY y)
    simp only [branchRawWords, ite_true]
    rw [reflectY_add, ← horizontalWords_map_translate]
    intro m R
    simp only [printedHorizontalTreeWords_response]
    exact congrArg star (ht m (printedHorizontalResponse R))

/-- Substitution of an actual reflected inherited child in a full branch
placement sum, including the child at the original anchor. -/
theorem printedPreparedBranch_horizontal_conserving_of_childSymbols {n d j : ℕ}
    {P : Fin (n + 2) → Type} [Countable (ChildPositions P)] (r : Fin (n + 2))
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (hD : dressingDefined (j + 1) z) (hZ : 1 + z ≠ 0)
    (F G : ∀ i, Position → P i → TreeWords) (hOther : ∀ i, i ≠ r → F i = G i)
    (w : ∀ i, P i → ℝ) (N : Fin (n + 2) → ℕ)
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hG : ∀ i, PlacedWordControl (w i) (G i) (N i))
    (hFw : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (hGw : ∀ i x y v, (G i (x + y) v).ResponseEq ((G i x v).map (translatePrintedWord y)))
    (hw : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    (a : ℝ) (s : ShellHistory j) (τ : ShellTree j) (e : P r ≃ τ.Positions j)
    (hWeight : ∀ p, w r p = τ.placementWeight j (e p)) (hN : N r = τ.valenceCap j)
    (hDz : ∀ i, dressingDefined i.val (s i).2) (hZz : ∀ i, 1 + (s i).2 ≠ 0)
    (hLeft : ∀ x p, F r x p = (branchRawWords a j s τ true x (e p)).flatMap (prepareWord z))
    (hRight : ∀ x p, G r x p = (branchRawWords a j s τ false x (e p)).flatMap (prepareWord z))
    (Echart : TiltedIsing.Impl.RG.InfraredShellData) (hEq : τ.HorizontalConserving a j s)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c k i ∈ allowedModes (j + 2)) :
    let v := torusConservingMomenta c k
    (∑' p : ChildPositions P, (placedChildren (j + 1) z 0 p F).symbol d c v) =
    ∑' p : ChildPositions P, (placedChildren (j + 1) z 0 p G).symbol d c v := by
  let : Countable (τ.Positions j) := τ.countable_positions j
  let : Countable (P r) := e.injective.countable
  let U (b : Bool) (x : Position) (p : P r) := branchRawWords a j s τ b x (e p)
  have hC := τ.words_placedWordControl a j s hZz hDz
  have hControl (b : Bool) : PlacedWordControl (w r) (U b) (N r) := by
    rw [hN, funext hWeight]
    have h : PlacedWordControl (τ.placementWeight j) (branchRawWords a j s τ b) (τ.valenceCap j) := by
      cases b
      · exact hC
      · exact hC.horizontal
    refine ⟨fun p => h.weight_ge_one (e p), fun x p M hM => h.valence x (e p) M hM, ?_, ?_⟩
    · obtain ⟨K, hK, hF⟩ := h.fields
      exact ⟨K, hK, fun x p M hM i => hF x (e p) M hM i⟩
    · intro m
      obtain ⟨C, hC, hF⟩ := h.moments m
      exact ⟨C, hC, fun x p => hF x (e p)⟩
  have hw' : Summable fun p => (w r p ^ 4)⁻¹ := by
    simp_rw [hWeight]
    exact e.summable_iff.mpr (τ.summable_placementWeight_inv_pow j)
  have ht (H : ∀ i, Position → P i → TreeWords) (b : Bool)
      (h : ∀ x p, H r x p = (U b x p).flatMap (prepareWord z)) (x : Position) (p : P r) :
      (H r x p).ResponseEq (((U b 0 p).map (translatePrintedWord x)).flatMap (prepareWord z)) := by
    have hT := branchRawWords_translate a j s τ b 0 x (e p)
    rw [zero_add] at hT
    rw [h x p]
    exact printedPreparedPolynomial_response_congr z hT
  apply printedPreparedBranch_conserving_eq_of_childSymbols r z hz hD hZ F G hOther
    w N hF hG hFw hGw hw (hControl true) (hControl false) hw'
    (ht F true hLeft) (ht G false hRight) Echart ?_ c k hk
  intro m γ p v hp
  simp only [U, branchRawWords, Bool.false_eq_true, ite_true, ite_false,
    show reflectY (0 : Position) = 0 from rfl]
  rw [e.tsum_eq (fun u => TreeWords.symbol ((τ.words a j s 0 u).map printedHorizontalWord) m γ v),
    e.tsum_eq (fun u => (τ.words a j s 0 u).symbol m γ v)]
  exact hEq m γ p hp

private abbrev branchPositions {j : ℕ} (c : Unit ⊕ ShellTree j) : Type :=
  match c with
  | .inl _ => Unit
  | .inr τ => τ.Positions j

private noncomputable def branchChild (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (b : Bool) :
    (c : Unit ⊕ ShellTree j) → Position → branchPositions c → TreeWords
  | .inl _, x, _ => localWord w x
  | .inr τ, x, p => (branchRawWords a j s τ b x p).flatMap (prepareWord z)

private noncomputable def branchWeight {j : ℕ} : (c : Unit ⊕ ShellTree j) → branchPositions c → ℝ
  | .inl _, _ => 1
  | .inr τ, p => τ.placementWeight j p

private def branchCap {j : ℕ} : Unit ⊕ ShellTree j → ℕ
  | .inl _ => 2
  | .inr τ => τ.valenceCap j

private theorem branchChild_cast (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (b : Bool)
    {c c' : Unit ⊕ ShellTree j} (h : c = c') (x : Position) (p : branchPositions c) :
    branchChild a j s w z b c x p =
      branchChild a j s w z b c' x (Equiv.cast (congrArg branchPositions h) p) := by
  subst c'
  rfl

private theorem branchChild_local_eq (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (b b' : Bool) {c : Unit ⊕ ShellTree j} {v : Unit} (h : c = .inl v) :
    branchChild a j s w z b c = branchChild a j s w z b' c := by
  subst c
  rfl

private theorem branchWeight_cast {j : ℕ} {c c' : Unit ⊕ ShellTree j} (h : c = c')
    (p : branchPositions c) :
    branchWeight c p = branchWeight c' (Equiv.cast (congrArg branchPositions h) p) := by
  subst c'
  rfl

private theorem branchChild_control (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (b : Bool)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (c : Unit ⊕ ShellTree j) :
    PlacedWordControl (branchWeight c) (branchChild a j s w z b c) (branchCap c) := by
  rcases c with _ | τ
  · exact local_control w
  have h := τ.words_placedWordControl a j s hZ hD
  cases b
  · exact h.prepare z
  · exact h.horizontal.prepare z

private theorem branchChild_translate (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ) (b : Bool)
    (c : Unit ⊕ ShellTree j) (x y : Position) (p : branchPositions c) :
    (branchChild a j s w z b c (x + y) p).ResponseEq
      ((branchChild a j s w z b c x p).map (translatePrintedWord y)) := by
  rcases c with _ | τ
  · exact localWord_translate_response w x y
  · exact prepared_translate_response_of_responseEq z y (branchRawWords_translate a j s τ b x y p)

private theorem branchChild_reflected_response (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (c : Unit ⊕ ShellTree j) (x : Position) (p : branchPositions c) :
    (branchChild a j s w z true c (reflectY x) p).ResponseEq
      ((branchChild a j s w z false c x p).map printedHorizontalWord) := by
  rcases c with _ | τ
  · exact printedLocalWord_horizontal_response w x
  · change TreeWords.ResponseEq (((τ.words a j s (reflectY (reflectY x)) p).map printedHorizontalWord).flatMap
      (prepareWord z)) (((τ.words a j s x p).flatMap (prepareWord z)).map printedHorizontalWord)
    rw [show reflectY (reflectY x) = x by simp [reflectY]]
    exact printedPreparedPolynomial_horizontal_response z _

/-- The mixed signed branch is horizontally invariant on the active
conserving tuples if its inherited children have this symmetry.
The one-child substitutions all act on the joint placement sum. -/
theorem printedBranch_horizontalConserving_of_children {n j : ℕ}
    (D : TiltedIsing.Impl.RG.InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : |(s (Fin.last _)).2| < 1)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (cs : Fin (n + 2) → Unit ⊕ ShellTree j)
    (hChild : ∀ i, match cs i with
      | .inl _ => True
      | .inr τ => τ.HorizontalConserving a j (s ∘ Fin.castSucc)) :
    ShellTree.HorizontalConserving a (j + 1) s (Sum.inr ⟨n, cs⟩) := by
  classical
  let past := s ∘ Fin.castSucc
  let w := (s (Fin.last _)).1
  let z := (s (Fin.last _)).2
  let b : ShellTree (j + 1) := .inr ⟨n, cs⟩
  let P (i : Fin (n + 2)) := branchPositions (cs i)
  let u (i : Fin (n + 2)) := branchWeight (cs i)
  let N (i : Fin (n + 2)) := branchCap (cs i)
  let F (T : Finset (Fin (n + 2))) (i : Fin (n + 2)) :=
    branchChild a j past w z (decide (i ∈ T)) (cs i)
  have hct (i : Fin (n + 2)) : Countable (P i) := by
    change Countable (branchPositions (cs i))
    cases cs i with
    | inl => infer_instance
    | inr τ => exact τ.countable_positions j
  let : Countable (ChildPositions P) := countable_childPositions hct
  have hDz : dressingDefined (j + 1) z := hD (Fin.last _)
  have hZz : 1 + z ≠ 0 := hZ (Fin.last _)
  have hn : ‖(z : ℂ)‖ < 1 := by simpa using hz
  have hControl (T : Finset (Fin (n + 2))) (i : Fin (n + 2)) :
      PlacedWordControl (u i) (F T i) (N i) :=
    branchChild_control a j past w z _ (fun i => hD i.castSucc) (fun i => hZ i.castSucc) _
  have hCov (T : Finset (Fin (n + 2))) (i : Fin (n + 2)) (x y : Position) (p : P i) :
      (F T i (x + y) p).ResponseEq ((F T i x p).map (translatePrintedWord y)) :=
    branchChild_translate a j past w z _ _ x y p
  have hw : Summable (fun p : ChildPositions P => ((childPlacementWeight u p) ^ 4)⁻¹) := by
    apply childPlacementWeight_summable_inv_pow
    · intro i
      change Summable (fun p : branchPositions (cs i) => ((branchWeight (cs i) p) ^ 4)⁻¹)
      cases cs i
      · exact (hasSum_fintype _).summable
      · exact ShellTree.summable_placementWeight_inv_pow j _
    · intro i p
      exact zero_le_one.trans ((hControl ∅ i).weight_ge_one p)
  intro d c k v hk
  let test (T : Finset (Fin (n + 2))) (p : ChildPositions P) :=
    (placedChildren (j + 1) z 0 p (F T)).symbol d c v
  have hReplace (T : Finset (Fin (n + 2))) : (∑' p, test T p) = ∑' p, test ∅ p := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert r T hr ih =>
      have hOther (i : Fin (n + 2)) (hi : i ≠ r) : F (insert r T) i = F T i := by
        simp only [F, Finset.mem_insert, hi, false_or]
      have hOne (child : Unit ⊕ ShellTree j) (h : cs r = child) :
          (∑' p, test (insert r T) p) = ∑' p, test T p := by
        rcases child with _ | τ
        · have hf : F (insert r T) = F T := by
            funext i
            by_cases hi : i = r
            · subst i
              exact branchChild_local_eq a j past w z _ _ h
            · exact hOther i hi
          simp only [test, hf]
        · let e : P r ≃ τ.Positions j := Equiv.cast (congrArg branchPositions h)
          let : Countable (P r) := hct r
          have hEq : τ.HorizontalConserving a j past := by
            simpa only [h] using hChild r
          refine printedPreparedBranch_horizontal_conserving_of_childSymbols r z hn hDz hZz
            (F (insert r T)) (F T) hOther u N (hControl _) (hControl _) (hCov _) (hCov _) hw
            a past τ e ?_ ?_ (fun i => hD i.castSucc) (fun i => hZ i.castSucc) ?_ ?_ D hEq c k hk
          · exact branchWeight_cast h
          · exact congrArg branchCap h
          · intro x p
            have hr' : decide (r ∈ insert r T) = true := by simp
            simp only [F, hr']
            exact branchChild_cast a j past w z _ h x p
          · intro x p
            have hr' : decide (r ∈ T) = false := by simp [hr]
            simp only [F, hr']
            exact branchChild_cast a j past w z _ h x p
      exact (hOne (cs r) rfl).trans ih
  let e := horizontalChildPositions (P := P) (fun i => Equiv.refl (P i))
  have hReflect (p : ChildPositions P) :
      (placedChildren (j + 1) z 0 (e p) (F Finset.univ)).ResponseEq
        ((placedChildren (j + 1) z 0 p (F ∅)).map printedHorizontalWord) := by
    let W : Fin (n + 2) → TreeWords := Fin.cases (motive := fun _ => TreeWords)
      (F ∅ 0 0 p.1) (fun i => F ∅ i.succ (0 + (p.2 i).1) (p.2 i).2)
    let Q : Fin (n + 2) → TreeWords := Fin.cases (motive := fun _ => TreeWords)
      (F Finset.univ 0 0 (e p).1) (fun i => F Finset.univ i.succ (0 + ((e p).2 i).1) ((e p).2 i).2)
    have he (i : Fin (n + 2)) : (Q i).ResponseEq ((W i).map printedHorizontalWord) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Q, W, Fin.cases_zero, F, Finset.mem_univ, Finset.notMem_empty, decide_true,
          decide_false, show (e p).1 = p.1 from rfl, show reflectY (0 : Position) = 0 from rfl] using
          branchChild_reflected_response a j past w z (cs 0) 0 p.1
      · change (F Finset.univ i.succ (0 + reflectY (p.2 i).1) (p.2 i).2).ResponseEq
          ((F ∅ i.succ (0 + (p.2 i).1) (p.2 i).2).map printedHorizontalWord)
        simpa only [F, zero_add, Finset.mem_univ, Finset.notMem_empty, decide_true, decide_false] using
          branchChild_reflected_response a j past w z (cs i.succ) (p.2 i).1 (p.2 i).2
    intro m R
    change (contractChildren (j + 1) z Q).response m R =
      TreeWords.response ((contractChildren (j + 1) z W).map printedHorizontalWord) m R
    exact (printedContractChildren_response_congr (j + 1) z he m R).trans
      (printedContractChildren_horizontal_response (j + 1) hz W m R)
  have hWords (p : ChildPositions P) : b.words a (j + 1) s 0 p =
      placedChildren (j + 1) z 0 p (F ∅) := by
    simp only [b, ShellTree.words]
    congr 1
    funext i
    change _ = branchChild a j past w z false (cs i)
    cases cs i <;> rfl
  change (∑' p : ChildPositions P, TreeWords.symbol ((b.words a (j + 1) s 0 p).map
    printedHorizontalWord) d c v) = ∑' p : ChildPositions P, (b.words a (j + 1) s 0 p).symbol d c v
  simp only [hWords]
  exact (tsum_congr fun p => (responseEq_symbol (hReflect p) d c v).symm).trans
    ((e.tsum_eq (test Finset.univ)).trans (hReplace Finset.univ))

/-- A conserving symbol reflection passes to the signed placement sum
against the reflected probe. D4 bounds both families in the same degree. -/
theorem printedTree_horizontal_hasSum_of_conserving {j d : ℕ} (a : ℝ) (s : ShellHistory (j + 1))
    (τ : ShellTree (j + 1)) (q : Probe (j + 2) (2 * (d + 1)))
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (h : τ.HorizontalConserving a (j + 1) s) :
    HasSum (placedTreeTest a (j + 1) s d (.inr τ) (printedHorizontalProbe q))
      ((∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d (.inr τ) q)) := by
  let : Countable (τ.Positions (j + 1)) := τ.countable_positions (j + 1)
  let W := τ.words a (j + 1) s 0
  let F (p : τ.Positions (j + 1)) : TreeWords := (W p).map printedHorizontalWord
  let q' := printedHorizontalProbe q
  have hW := (τ.words_placedWordControl a (j + 1) s hZ hD).summable_symbolMass
    (τ.summable_placementWeight_inv_pow (j + 1)) 0 d
  have hF : Summable fun p => (F p).symbolMass d :=
    hW.congr fun p => (TreeWords.symbolMass_horizontal (W p) d).symm
  obtain ⟨v, hLeft, hRight⟩ := printedTorusPairing_hasSum_of_conservingEquality F W q' hF hW
    (fun p hp => h d q'.color p hp)
  have hOrig := (treeValue_iff_hasSum_placedTreeTest.mp (Functional.treeValue_correct
    (a := a) (j := j + 1) (s := s) (d := d) (τ := .inr τ) (q := q) hZ hD)).2
  have hRef : HasSum (fun p => torusPairing q' ((F p).symbol d q'.color))
      ((∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d (.inr τ) q)) := by
    refine (hOrig.star.mul_left _).congr_fun fun p => ?_
    rw [show q'.color = q.color from printedHorizontalProbe_color q]
    exact printedHorizontalTreeWords_torusPairing q (W p)
  exact (hLeft.unique hRef) ▸ hRight

/-- Complete horizontal reflection of the joint positive-shell branch
placement sum, given the conserving reflection of its inherited children. -/
theorem printedPreparedBranch_horizontal_hasSum_of_childSymbols {n d j : ℕ}
    (D : TiltedIsing.Impl.RG.InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : |(s (Fin.last _)).2| < 1)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (cs : Fin (n + 2) → Unit ⊕ ShellTree j)
    (hChild : ∀ i, match cs i with
      | .inl _ => True
      | .inr τ => τ.HorizontalConserving a j (s ∘ Fin.castSucc))
    (q : Probe (j + 2) (2 * (d + 1))) :
    let τ : ShellTree (j + 1) := .inr ⟨n, cs⟩
    HasSum (placedTreeTest a (j + 1) s d (.inr τ) (printedHorizontalProbe q))
      ((∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d (.inr τ) q)) :=
  printedTree_horizontal_hasSum_of_conserving a s _ q hD hZ
    (printedBranch_horizontalConserving_of_children D a s hz hD hZ cs hChild)

end TiltedIsing.Impl.Reference.GMT17Printed
