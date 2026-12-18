-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedContractionReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # Reflected printed trees whose endpoints are all local quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ComplexConjugate

/-- The tree has only positive-shell quartic endpoints. A unary
continuation inherits its child's endpoint condition. -/
@[expose] def ShellTree.HasOnlyLocalEndpoints : (j : ℕ) → ShellTree j → Prop
  | 0, _ => False
  | j + 1, .inl τ => HasOnlyLocalEndpoints j τ
  | j + 1, .inr ⟨_, cs⟩ => ∀ i, match cs i with
    | .inl _ => True
    | .inr τ => HasOnlyLocalEndpoints j τ

private def horizontalPosition : Equiv.Perm Position :=
  (show Function.Involutive (reflectY : Position → Position) from fun x => by simp [reflectY]).toPerm _

private def horizontalChildPositions {n : ℕ} {P : Fin (n + 1) → Type}
    (e : ∀ i, Equiv.Perm (P i)) : Equiv.Perm (ChildPositions P) :=
  (e 0).prodCongr (Equiv.piCongrRight fun i => horizontalPosition.prodCongr (e i.succ))

/-- Reflect each relative translation and recursively reindex each child
with only local endpoints. The fresh local endpoints require no
compensating anchor shift. -/
private def ShellTree.horizontalLocalPlacement :
    (j : ℕ) → (τ : ShellTree j) → Equiv.Perm (τ.Positions j)
  | 0, _ => Equiv.refl _
  | j + 1, .inl τ => horizontalLocalPlacement j τ
  | j + 1, .inr ⟨n, cs⟩ => horizontalChildPositions fun i =>
    match (motive := (c : Unit ⊕ ShellTree j) → Equiv.Perm (match c with
      | .inl _ => Unit
      | .inr τ => τ.Positions j)) (cs i) with
    | .inl _ => Equiv.refl _
    | .inr τ => horizontalLocalPlacement j τ

private theorem placedChildren_horizontal_response {n : ℕ} {P : Fin (n + 1) → Type}
    {j : ℕ} {z : ℝ} (hz : |z| < 1) (x : Position) (p : ChildPositions P)
    (e : ∀ i, Equiv.Perm (P i)) (F : ∀ i, Position → P i → TreeWords)
    (hF : ∀ i x v, (F i (reflectY x) (e i v)).ResponseEq ((F i x v).map printedHorizontalWord)) :
    (placedChildren j z (reflectY x) (horizontalChildPositions e p) F).ResponseEq
      ((placedChildren j z x p F).map printedHorizontalWord) := by
  let f (y : Position) (q : ChildPositions P) : Fin (n + 1) → TreeWords :=
    Fin.cases (F 0 y q.1) (fun i => F i.succ (y + (q.2 i).1) (q.2 i).2)
  let p' := horizontalChildPositions e p
  have h (i : Fin (n + 1)) : (f (reflectY x) p' i).ResponseEq ((f x p i).map printedHorizontalWord) := by
    refine Fin.cases (hF 0 x p.1) (fun k => ?_) i
    change (F k.succ (reflectY x + reflectY (p.2 k).1)
      (e k.succ (p.2 k).2)).ResponseEq ((F k.succ (x + (p.2 k).1) (p.2 k).2).map printedHorizontalWord)
    rw [← reflectY_add]
    exact hF _ _ _
  intro d R
  change (contractChildren j z (f (reflectY x) p')).response d R =
    TreeWords.response ((contractChildren j z (f x p)).map printedHorizontalWord) d R
  exact (printedContractChildren_response_congr j z h d R).trans
    (printedContractChildren_horizontal_response j hz (f x p) d R)

private theorem printedPrepare_horizontal_of_responseEq (z : ℝ) {P Q : TreeWords}
    (h : P.ResponseEq (Q.map printedHorizontalWord)) :
    TreeWords.ResponseEq (P.flatMap (prepareWord z)) ((Q.flatMap (prepareWord z)).map printedHorizontalWord) :=
  fun d R => (printedPreparedPolynomial_response_congr z h d R).trans
    (printedPreparedPolynomial_horizontal_response z Q d R)

/-- At every depth the complete signed tree with only local endpoints
transforms under reflection at its original guard and relative placement.
The induction includes the unary preparation and the full signed
branching contraction. -/
private theorem printedLocalTreeWords_horizontal_response (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hz : ∀ i, |(s i).2| < 1) (τ : ShellTree j) (hτ : τ.HasOnlyLocalEndpoints j)
    : ∀ (x : Position) (p : τ.Positions j),
    (τ.words a j s (reflectY x) (τ.horizontalLocalPlacement j p)).ResponseEq
      ((τ.words a j s x p).map printedHorizontalWord) := by
  induction j with
  | zero => exact False.elim hτ
  | succ j ih =>
    let z := (s (Fin.last _)).2
    have hz' (i : Fin (j + 1)) : |((s ∘ Fin.castSucc) i).2| < 1 := hz _
    intro x p
    rcases τ with τ | ⟨n, cs⟩
    · let F := τ.words a j (s ∘ Fin.castSucc) x p
      let G := τ.words a j (s ∘ Fin.castSucc) (reflectY x) (τ.horizontalLocalPlacement j p)
      have h := printedPrepare_horizontal_of_responseEq z (ih _ hz' τ hτ x p)
      intro d R
      change (contractChildren (j + 1) z (fun _ : Fin 1 => G.flatMap (prepareWord z))).response d R =
        TreeWords.response ((contractChildren (j + 1) z
          (fun _ : Fin 1 => F.flatMap (prepareWord z))).map printedHorizontalWord) d R
      exact (printedContractChildren_response_congr (j + 1) z (s := 0)
        (fun _ => h) d R).trans
        (printedContractChildren_horizontal_response (j + 1) (hz _) (fun _ : Fin 1 => F.flatMap (prepareWord z)) d R)
    · let P (c : Unit ⊕ ShellTree j) : Type := match c with
        | .inl _ => Unit
        | .inr u => u.Positions j
      let e (c : Unit ⊕ ShellTree j) : Equiv.Perm (P c) := match c with
        | .inl _ => Equiv.refl _
        | .inr u => u.horizontalLocalPlacement j
      let F (c : Unit ⊕ ShellTree j) : Position → P c → TreeWords := match c with
        | .inl _ => fun y _ => localWord (s (Fin.last _)).1 y
        | .inr u => fun y v => (u.words a j (s ∘ Fin.castSucc) y v).flatMap (prepareWord z)
      have hF (c : Unit ⊕ ShellTree j) (hc : match c with
          | .inl _ => True
          | .inr u => u.HasOnlyLocalEndpoints j) (y : Position) (v : P c) :
          (F c (reflectY y) (e c v)).ResponseEq ((F c y v).map printedHorizontalWord) := by
        rcases c with _ | u
        · exact printedLocalWord_horizontal_response _ y
        · exact printedPrepare_horizontal_of_responseEq z (ih _ hz' u hc y v)
      let I := fun i : Fin (n + 2) => P (cs i)
      let tree : ShellTree (j + 1) := .inr ⟨n, cs⟩
      have hWords (y : Position) (u : ChildPositions I) :
          tree.words a (j + 1) s y u =
            placedChildren (P := I) (j + 1) z y u (fun i => F (cs i)) := by
        simp only [tree, ShellTree.words]
        congr 1
      have hPlacement : tree.horizontalLocalPlacement (j + 1) p =
          horizontalChildPositions (P := I) (fun i => e (cs i)) p := rfl
      have hChild : ∀ i, match cs i with
          | .inl _ => True
          | .inr u => u.HasOnlyLocalEndpoints j := hτ
      change (tree.words a (j + 1) s (reflectY x) (tree.horizontalLocalPlacement (j + 1) p)).ResponseEq
        ((tree.words a (j + 1) s x p).map printedHorizontalWord)
      rw [hPlacement, hWords (reflectY x) (horizontalChildPositions (P := I) (fun i => e (cs i)) p),
        hWords x p]
      exact placedChildren_horizontal_response (P := I) (j := j + 1) (z := z)
        (hz _) x p (fun i => e (cs i)) (fun i => F (cs i)) (fun i => hF (cs i) (hChild i))

/-- Reflection of the actual whole-tree value for every guarded tree
with positive-shell quartic endpoints. D4 supplies the placement mass. -/
theorem printedLocalTree_horizontal (a : ℝ) (j d : ℕ) (s : ShellHistory (j + 1))
    (hz : ∀ i, |(s i).2| < 1) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i, dressingDefined i.val (s i).2)
    (τ : ShellTree (j + 1)) (hτ : τ.HasOnlyLocalEndpoints (j + 1))
    (q : Probe (j + 2) (2 * (d + 1))) :
    Functional.treeValue a (j + 1) s d (.inr τ) (printedHorizontalProbe q) =
      (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d (.inr τ) q) := by
  let e := τ.horizontalLocalPlacement (j + 1)
  let c := ∏ i, horizontalFieldSign (q.color i)
  let q' := printedHorizontalProbe q
  let I := τ.Positions (j + 1)
  let f : I → ℂ := placedTreeTest a (j + 1) s d (.inr τ) q
  let g : I → ℂ := placedTreeTest a (j + 1) s d (.inr τ) q'
  have hp (p : I) : g (e p) = c * star (f p) := by
    let P := τ.words a (j + 1) s 0 p
    let Q := τ.words a (j + 1) s 0 (e p)
    have hQ : Q.ResponseEq (P.map printedHorizontalWord) :=
      printedLocalTreeWords_horizontal_response a (j + 1) s hz τ hτ 0 p
    have h := hQ.torusPairing_eq (d := d) q'
    simp only [q', printedHorizontalProbe_color] at h
    change torusPairing q' (Q.symbol d q'.color) = c * star (torusPairing q (P.symbol d q.color))
    rw [show q'.color = q.color from printedHorizontalProbe_color q]
    exact h.trans (printedHorizontalTreeWords_torusPairing q P)
  have hs : Summable f :=
    Summable.of_norm (treePlacement_summable_at a (j + 1) s hZ hD d (.inr τ) q).1
  have H : HasSum (g ∘ e) (c * star (∑' p, f p)) :=
    (hs.hasSum.star.mul_left c).congr_fun hp
  change (∑' p, g p) = c * star (∑' p, f p)
  exact (e.hasSum_iff.mp H).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
