-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPlacementFibres
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchFiniteFibre
import Mathlib.Tactic

/-! # One reflected inherited child in the joint signed placement sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Substitute one inherited child in the joint placement sum once
the two unprepared polynomials agree on alternating tests at the
compensated anchor. The other children are fixed on the receiving
fibre. Choosing a complementary anchor frees the receiving translation
even when the chosen child is the original first child. -/
theorem printedPreparedBranch_horizontal_hasSum_of_alternating {n J d j : ℕ}
    {P : Fin (n + 2) → Type} [Countable (ChildPositions P)]
    (w : ∀ i, P i → ℝ) (N : Fin (n + 2) → ℕ)
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (n + 2))
    (F G : ∀ i, Position → P i → TreeWords)
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hG : ∀ i, PlacedWordControl (w i) (G i) (N i))
    (hFw : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (hGw : ∀ i x y v, (G i (x + y) v).ResponseEq ((G i x v).map (translatePrintedWord y)))
    (hw : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    (a : ℝ) (past : ShellHistory j) (τ : ShellTree j) (e : P r ≃ τ.Positions j)
    (σ : Equiv.Perm (τ.Positions j)) (δ : τ.Positions j → Position)
    (hOther : ∀ i, i ≠ r → F i = G i)
    (hLeft : ∀ x p, F r x p =
      ((τ.words a j past (reflectY x) (e p)).map printedHorizontalWord).flatMap (prepareWord z))
    (hRight : ∀ x p, G r x p =
      (τ.words a j past x (e p)).flatMap (prepareWord z))
    (hchild : ∀ (p : τ.Positions j) (m : ℕ) (A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      TreeWords.response ((τ.words a j past 0 p).map printedHorizontalWord) m A =
        (τ.words a j past (δ p) (σ p)).response m A) :
    ∃ v : ℂ,
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p F).symbol d q.color)) v ∧
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p G).symbol d q.color)) v := by
  classical
  let anchor : Fin (n + 2) := if r = 0 then 1 else 0
  have hr : anchor ≠ r := by
    by_cases h : r = 0
    · simp [anchor, h]
    · simpa [anchor, h] using (Ne.symm h)
  let E (i : Fin (n + 2)) : Equiv.Perm (P i) :=
    if h : i = r then h.symm ▸ (e.trans (σ.trans e.symm)) else Equiv.refl _
  let R := Equiv.piCongrRight E
  refine printedPreparedBranch_hasSum_of_translationFibres w N z hD hZ q anchor r hr
    F G R hF hG hFw hGw hw ?_
  intro y p
  let O (i : {i : Fin (n + 2) // i ≠ r}) := F i.val (y.val i.val) (p i.val)
  obtain ⟨c, hL, hR⟩ := printedPreparedBranch_horizontal_fibre_hasSum_of_alternating
    hJ z hz hD hZ q r O a past τ (e (p r)) (σ (e (p r))) (δ (e (p r))) (hchild _)
  have hleft (x : Position) :
      (fun i => F i (Function.update y.val r x i) (p i)) =
        (fun i => if h : i = r then
          ((τ.words a j past (reflectY x) (e (p r))).map printedHorizontalWord).flatMap (prepareWord z)
          else O ⟨i, h⟩) := by
    funext i
    by_cases hi : i = r
    · subst i
      simpa only [Function.update_self, dite_true] using hLeft x (p r)
    · simp only [Function.update_of_ne hi, dite_eq_right hi, O]
  have hright (x : Position) :
      (fun i => G i (Function.update y.val r x i) (R p i)) =
        (fun i => if h : i = r then
          (τ.words a j past x (σ (e (p r)))).flatMap (prepareWord z) else O ⟨i, h⟩) := by
    funext i
    by_cases hi : i = r
    · subst i
      have h : e (R p r) = σ (e (p r)) := by simp [R, E]
      simp only [Function.update_self, dite_true, hRight, h]
    · have hp : R p i = p i := by simp [R, E, hi]
      simp only [Function.update_of_ne hi, hp, dite_eq_right hi, O, hOther i hi]
  refine ⟨c, hL.congr_fun fun x => ?_, hR.congr_fun fun x => ?_⟩
  · simp only [hleft x]
  · simp only [hright x]

/-- The compensated alternating comparison is proved for the actual
bare top child. Thus its reflection may be substituted in the full
positive-shell joint branch sum with the other prepared children fixed. -/
theorem printedPreparedBranch_horizontal_topChild_hasSum {n J d k : ℕ}
    {P : Fin (n + 2) → Type} [Countable (ChildPositions P)]
    (w : ∀ i, P i → ℝ) (N : Fin (n + 2) → ℕ)
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (n + 2))
    (F G : ∀ i, Position → P i → TreeWords)
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hG : ∀ i, PlacedWordControl (w i) (G i) (N i))
    (hFw : ∀ i x y v, (F i (x + y) v).ResponseEq ((F i x v).map (translatePrintedWord y)))
    (hGw : ∀ i x y v, (G i (x + y) v).ResponseEq ((G i x v).map (translatePrintedWord y)))
    (hw : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    (a w₀ : ℝ) (endpoints : Fin (k + 1) → BareEndpoint) (e : P r ≃ ShellTree.Positions 0 ⟨k, endpoints⟩)
    (hOther : ∀ i, i ≠ r → F i = G i)
    (hLeft : ∀ x p, let W := ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨k, endpoints⟩ (reflectY x) (e p)
      F r x p = (W.map printedHorizontalWord).flatMap (prepareWord z))
    (hRight : ∀ x p, let W := ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨k, endpoints⟩ x (e p)
      G r x p = W.flatMap (prepareWord z)) :
    ∃ v : ℂ,
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p F).symbol d q.color)) v ∧
      HasSum (fun p : ChildPositions P => torusPairing q ((placedChildren J z 0 p G).symbol d q.color)) v := by
  refine printedPreparedBranch_horizontal_hasSum_of_alternating (j := 0) w N hJ z hz hD hZ q r
    F G hF hG hFw hGw hw a (fun _ => (w₀, 0)) ⟨k, endpoints⟩ e
    (printedHorizontalTopPlacement endpoints) (fun _ => (endpoints 0).horizontalShift)
    hOther hLeft hRight ?_
  intro p m A
  have h := printedTopWords_horizontal_response (s := k) (d := m) a w₀ endpoints p 0 A
  have h0 : reflectY (0 : Position) + (endpoints 0).horizontalShift = (endpoints 0).horizontalShift := by
    change (0 : Position) + (endpoints 0).horizontalShift = (endpoints 0).horizontalShift
    exact zero_add _
  rw [h0] at h
  change TreeWords.response
    ((ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨k, endpoints⟩ 0 p).map printedHorizontalWord)
    m A.toMultilinearMap =
    (ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨k, endpoints⟩ (endpoints 0).horizontalShift
      (printedHorizontalTopPlacement endpoints p)).response m A.toMultilinearMap
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
