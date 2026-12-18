-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedCharge
import Mathlib.Tactic

/-! # Charge balance on printed trees with inherited positive-shell children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Whether every positive-shell child of the tree is inherited.
Shell-zero vertices still have their full bare endpoint family. -/
@[expose] def ShellTree.OnlyInherited : (j : ℕ) → ShellTree j → Prop
  | 0, _ => True
  | j + 1, .inl τ => OnlyInherited j τ
  | j + 1, .inr ⟨_, children⟩ =>
    ∀ i, match children i with
      | .inl _ => False
      | .inr τ => OnlyInherited j τ

/-- At any depth and physical placement, with only inherited children at
positive-shell vertices, the actual prepared words have charge balance
in the ordered response. The top tree may have any number of bare
endpoints. Both the carry and every fast term enter their original shell. -/
theorem printedPreparedTree_orderedChargeBalanced_of_onlyInherited
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hτ : τ.OnlyInherited j) (hzero : (s 0).2 = 0)
    (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (p : τ.Positions j) (x : Position) (z : ℝ) :
    TreeWords.OrderedChargeBalanced ((τ.words a j s x p).flatMap (prepareWord z)) := by
  induction j generalizing x z with
  | zero =>
    have hs : s = fun _ => ((s 0).1, 0) := by
      funext i
      rw [Fin.eq_zero i]
      exact Prod.ext rfl hzero
    rw [hs]
    exact printedPreparedTopChild_response_eq_zero_of_unbalanced a (s 0).1 z τ p x
  | succ j ih =>
    let past : ShellHistory j := s ∘ Fin.castSucc
    let zin := (s (Fin.last (j + 1))).2
    have hprev : (past 0).2 = 0 := hzero
    have hprevGuard (i : Fin (j + 1)) : ‖((past i).2 : ℂ)‖ < 1 := hguard i.castSucc
    rcases τ with τ | ⟨k, children⟩
    · have hp := ih past τ hτ hprev hprevGuard p x zin
      rw [ShellTree.words]
      exact (printedContractChildren_orderedChargeBalanced_of_children
        (s := 0) (j + 1) zin (hguard _) _ (fun _ => hp)).prepare z
    · let P (t : Unit ⊕ ShellTree j) : Type :=
        match t with
        | .inl _ => Unit
        | .inr τ => τ.Positions j
      let W (t : Unit ⊕ ShellTree j) (y : Position) : P t → TreeWords :=
        match t with
        | .inl _ => fun _ => localWord (s (Fin.last (j + 1))).1 y
        | .inr τ => fun q => (τ.words a j past y q).flatMap (prepareWord zin)
      have hW (t : Unit ⊕ ShellTree j) (y : Position)
          (ht : match t with | .inl _ => False | .inr τ => τ.OnlyInherited j) (q : P t) :
          (W t y q).OrderedChargeBalanced := by
        rcases t with _ | τ
        · exact ht.elim
        · exact ih past τ ht hprev hprevGuard q y zin
      have hwords :
          ShellTree.words a (j + 1) s (.inr ⟨k, children⟩) x p =
            placedChildren (P := fun i => P (children i)) (j + 1) zin x p
              (fun i => W (children i)) := by
        rw [ShellTree.words]
        congr 1
        funext i
        cases children i <;> rfl
      rw [hwords]
      apply TreeWords.OrderedChargeBalanced.prepare
      unfold placedChildren
      refine printedContractChildren_orderedChargeBalanced_of_children
        (j + 1) zin (hguard _) _ ?_
      refine Fin.cases ?_ (fun i => ?_)
      · simpa only [Fin.cases_zero] using hW (children 0) x (hτ 0) p.1
      · simpa only [Fin.cases_succ] using
          hW (children i.succ) (x + (p.2 i).1) (hτ i.succ) (p.2 i).2

end TiltedIsing.Impl.Reference.GMT17Printed
