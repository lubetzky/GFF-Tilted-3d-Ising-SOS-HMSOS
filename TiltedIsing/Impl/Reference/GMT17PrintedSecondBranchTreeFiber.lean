-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeFiberProjection
import Mathlib.Tactic

/-! # Resolved sources of a whole printed branching tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- At a fixed printed branching tree the free choices are the parent
degree assignment and retained embedding, the sources of the prescribed
child shapes, and the original relative parent translations. -/
abbrev SecondBranchTreeSources {n : ℕ} (d : ℕ) (child : Fin (n + 2) → Unit ⊕ ShellTree 0) :=
  Σ degree : Fin (n + 2) → ℕ, (Fin (2 * (d + 1)) ↪ PlaneSlot degree) ×
    (∀ i, {src : SecondCompleteChildIndex (degree i) //
      secondCompletePrintedChild (degree i) src = child i}) × (Fin (n + 1) → Position)

/-- Membership in a projected branch fibre prescribes the child shapes
uniformly over the relative placements and the parent embedding. -/
theorem secondCompleteBranchTree_shape_eq {n d : ℕ}
    (A : SecondCompleteRelativeIndex (n + 1) d) (child : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (h : (secondCompletePrintedPlacement A).map (fun p => p.1.val) = some (.inr ⟨n, child⟩)) :
    ∀ i, secondCompletePrintedChild (A.1 i) (A.2.2.2 i) = child i := by
  rw [secondCompletePrintedPlacement_branch_tree] at h
  have he := Sum.inr.inj (Option.some.inj h)
  exact congrFun (eq_of_heq (Sigma.mk.inj he).2)

/-- Reindex the projected tree fibre without changing the signed
resolved choices. The inverse restores each child to its printed
anchor before reading the relative translations. -/
def secondCompleteBranchTreeSourcesEquiv {n : ℕ} (d : ℕ) (child : Fin (n + 2) → Unit ⊕ ShellTree 0) :
    SecondBranchTreeSources d child ≃
      {A : SecondCompleteRelativeIndex (n + 1) d //
        (secondCompletePrintedPlacement A).map Sigma.fst =
          some ⟨(.inr ⟨n, child⟩ : ShellTree 1), rfl⟩} where
  toFun A := by
    obtain ⟨degree, e, sources, x⟩ := A
    let B := secondCompleteRelativeOfPrinted e x (fun i => (sources i).val)
    refine ⟨B, ?_⟩
    have h : (fun i => secondCompletePrintedChild (B.1 i) (B.2.2.2 i)) = child :=
      funext fun i => (sources i).property
    let S := {τ : ShellTree 1 // secondParentOrder τ = n + 1}
    change some (⟨.inr ⟨n, fun i => secondCompletePrintedChild (B.1 i) (B.2.2.2 i)⟩, rfl⟩ : S) =
      some (⟨.inr ⟨n, child⟩, rfl⟩ : S)
    rw [h]
  invFun A := by
    obtain ⟨A, h⟩ := A
    have hc : (secondCompletePrintedPlacement A).map (fun p => p.1.val) =
        some (.inr ⟨n, child⟩) := by
      have hh := congrArg (Option.map Subtype.val) h
      rw [Option.map_map, Option.map_some] at hh
      exact hh
    have ht := secondCompleteBranchTree_shape_eq A child hc
    obtain ⟨degree, e, x, sources⟩ := A
    let E := secondParentChildShift (fun i => secondCompletePrintedChildOffset (degree i) (sources i))
    exact ⟨degree, e, (fun i => ⟨sources i, ht i⟩), E.symm x⟩
  left_inv A := by
    obtain ⟨degree, e, sources, x⟩ := A
    let E := secondParentChildShift (fun i => secondCompletePrintedChildOffset (degree i) (sources i).val)
    change (⟨degree, e, sources, E.symm (E x)⟩ : SecondBranchTreeSources d child) = _
    rw [Equiv.symm_apply_apply]
  right_inv A := by
    apply Subtype.ext
    obtain ⟨⟨degree, e, x, sources⟩, h⟩ := A
    let E := secondParentChildShift (fun i => secondCompletePrintedChildOffset (degree i) (sources i))
    change (⟨degree, e, E (E.symm x), sources⟩ : SecondCompleteRelativeIndex (n + 1) d) = _
    rw [Equiv.apply_symm_apply]

/-- The full double sum over the printed placements and their fibres is
the sum over the original joint relative translations and child sources
of the specified branching tree. -/
theorem secondCompleteBranchTreeSources_tsum_eq {n d : ℕ}
    (child : Fin (n + 2) → Unit ⊕ ShellTree 0)
    (F : SecondCompleteRelativeIndex (n + 1) d → ℂ) (hF : Summable F) :
    let τ : {τ : ShellTree 1 // secondParentOrder τ = n + 1} := ⟨.inr ⟨n, child⟩, rfl⟩
    (∑' p : τ.val.Positions 1, ∑' t :
      {A : SecondCompleteRelativeIndex (n + 1) d // secondCompletePrintedPlacement A = some ⟨τ, p⟩},
      F t.val) =
      ∑' s : SecondBranchTreeSources d child,
        F (secondCompleteRelativeOfPrinted s.2.1 s.2.2.2 (fun i => (s.2.2.1 i).val)) := by
  intro τ
  rw [secondCompleteTreeFiber_tsum_eq τ F hF]
  let E := secondCompleteBranchTreeSourcesEquiv d child
  apply Eq.trans (Equiv.tsum_eq E (fun t => F t.val)).symm
  apply tsum_congr
  intro s
  obtain ⟨degree, e, sources, x⟩ := s
  rfl

/-- The actual conserving tests on the fibres of a branching printed
tree can be taken over its original relative translations and child
sources. The order bound is
`secondCompleteRelativeTest_summable_norm_order`. -/
theorem secondCompletePrintedBranchTests_tsum_eq :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ)
        (child : Fin (n + 2) → Unit ⊕ ShellTree 0),
        let τ : {τ : ShellTree 1 // secondParentOrder τ = n + 1} := ⟨.inr ⟨n, child⟩, rfl⟩
        (∑' p : τ.val.Positions 1, ∑' t :
          {A : SecondCompleteRelativeIndex (n + 1) d // secondCompletePrintedPlacement A = some ⟨τ, p⟩},
          torusPairing q (secondCompletePrintedSymbol a w z t.val q.color)) =
        ∑' s : SecondBranchTreeSources d child,
          torusPairing q (secondCompletePrintedSymbol a w z
            (secondCompleteRelativeOfPrinted s.2.1 s.2.2.2 (fun i => (s.2.2.1 i).val)) q.color) := by
  obtain ⟨r, hr, H⟩ := secondCompleteRelativeTest_summable_norm_order
  refine ⟨r, hr, fun a w ha hw z hz d hd q n child => ?_⟩
  let F (A : SecondCompleteRelativeIndex (n + 1) d) :=
    torusPairing q (secondCompletePrintedSymbol a w z A q.color)
  have hF : Summable F := ((H a w ha hw z hz d hd q (n + 1)).of_norm).congr
    (fun A => (secondCompletePrintedTest_eq_relative a w z A q).symm)
  exact secondCompleteBranchTreeSources_tsum_eq child F hF

end TiltedIsing.Impl.Reference.GMT17Printed
