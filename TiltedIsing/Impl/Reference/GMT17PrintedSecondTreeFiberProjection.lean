-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedAnchorTerms
import Mathlib.Tactic

/-! # Forgetting the placement after summing the resolved fibres of a tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- For a branching vertex the tree component of its resolved source
depends only on the child tree shapes. The child offsets determine the
printed placement within that tree. -/
theorem secondCompletePrintedPlacement_branch_tree {n d : ℕ}
    (A : SecondCompleteRelativeIndex (n + 1) d) :
    (secondCompletePrintedPlacement A).map (fun p => p.1.val) =
      some (.inr ⟨n, fun i => secondCompletePrintedChild (A.1 i) (A.2.2.2 i)⟩) := rfl

/-- Recover the dependent placement in a fibre of the first projection. -/
def projectedFiberPlacement {T : Type} {P : T → Type}
    (τ : T) (o : Option (Sigma P)) (h : o.map Sigma.fst = some τ) :
    {p : P τ // o = some ⟨τ, p⟩} :=
  match o, h with
  | none, h => nomatch h
  | some ⟨σ, p⟩, h => by
    have hστ : σ = τ := Option.some.inj h
    subst σ
    exact ⟨p, rfl⟩

private theorem projectedFiberPlacement_val {T : Type} {P : T → Type}
    (τ : T) (o : Option (Sigma P)) (h : o.map Sigma.fst = some τ)
    (p : P τ) (hp : o = some ⟨τ, p⟩) :
    (projectedFiberPlacement τ o h).val = p := by
  subst o
  rfl

/-- Once all printed placements of one tree are summed, the dependent
placement fibres are precisely the fibre of the projected tree map.
This equivalence keeps every resolved source and all its relative positions. -/
def secondCompleteTreeFiberEquiv {n d : ℕ} (τ : {τ : ShellTree 1 // secondParentOrder τ = n}) :
    (Σ p : τ.val.Positions 1,
      {A : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement A = some ⟨τ, p⟩}) ≃
      {A : SecondCompleteRelativeIndex n d //
        (secondCompletePrintedPlacement A).map Sigma.fst = some τ} where
  toFun b := ⟨b.2.val, by rw [b.2.property]; rfl⟩
  invFun A :=
    let p := projectedFiberPlacement τ (secondCompletePrintedPlacement A.val) A.property
    ⟨p.val, A.val, p.property⟩
  left_inv b := by
    obtain ⟨p, A, hA⟩ := b
    have hT : (secondCompletePrintedPlacement A).map Sigma.fst = some τ := by rw [hA]; rfl
    let q := projectedFiberPlacement τ (secondCompletePrintedPlacement A) hT
    have hp : q.val = p := projectedFiberPlacement_val τ _ hT p hA
    change (⟨q.val, A, q.property⟩ : Σ p : τ.val.Positions 1,
      {A : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement A = some ⟨τ, p⟩}) =
      ⟨p, A, hA⟩
    apply Sigma.ext hp
    have hh (u : SecondCompleteRelativeIndex n d) :
        secondCompletePrintedPlacement u = some ⟨τ, q.val⟩ ↔
          secondCompletePrintedPlacement u = some ⟨τ, p⟩ := by rw [hp]
    exact (Subtype.heq_iff_coe_eq hh).mpr rfl
  right_inv A := rfl

/-- The joint sum over placements and their fibres equals the sum over
the projected tree fibre. Absolute summability is used at this one
tree before reindexing. -/
theorem secondCompleteTreeFiber_tsum_eq {n d : ℕ}
    (τ : {τ : ShellTree 1 // secondParentOrder τ = n})
    (F : SecondCompleteRelativeIndex n d → ℂ) (hF : Summable F) :
    (∑' p : τ.val.Positions 1, ∑' A :
      {A : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement A = some ⟨τ, p⟩},
        F A.val) =
    ∑' A : {A : SecondCompleteRelativeIndex n d //
      (secondCompletePrintedPlacement A).map Sigma.fst = some τ}, F A.val := by
  let E := secondCompleteTreeFiberEquiv (d := d) τ
  let G (A : {A : SecondCompleteRelativeIndex n d //
      (secondCompletePrintedPlacement A).map Sigma.fst = some τ}) := F A.val
  have hG : Summable G := hF.comp_injective Subtype.val_injective
  have h := E.summable_iff.mpr hG
  change (∑' p, ∑' A, (G ∘ E) ⟨p, A⟩) = ∑' A, G A
  exact h.tsum_sigma.symm.trans (Equiv.tsum_eq E G)

end TiltedIsing.Impl.Reference.GMT17Printed
