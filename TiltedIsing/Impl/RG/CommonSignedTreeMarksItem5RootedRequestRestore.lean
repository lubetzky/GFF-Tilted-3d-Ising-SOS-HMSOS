-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedLabelRestore

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildTransportComp

/-! # The request lists on a restored branching placement -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

/-- The translated complete label and the restored rooted label read the
same request list at each child. Their empty-word site tags agree as well.
This identifies the dependent child carriers before comparing the actual
recursive indices in those carriers. -/
theorem item5_rootedBranch_requestTable_restore
    {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k : Item5WickMark h)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
    let v := item5BranchAddressAt owner p h c k
    let v₀ := item5BranchAddressAt owner p₀ h c k
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let l₀ := Prod.fst ∘ p₀.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let y₀ := Prod.snd ∘ p₀.1 ∘ Fin.natAdd (q + q)
    let table {e : SourceWord} (w : Item5CenteredAddress a e) (L : Fin n → JetLeg)
        (Y : Fin n → Pt) : Option ℕ × List Item5ChildRequest :=
      let selected : Bool := match w.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      (if j ≠ 0 ∧ subword e w.1 i = [] ∧ selected = false then some j else none,
        w.childRequests (D := D) H H' Γ Γ' mask L Y i)
    table (v₀.translateWord u) l₀ (fun p => y₀ p + u) = table v l y := by
  intro p p₀ v v₀ l l₀ y y₀ table
  obtain ⟨hf, hs⟩ := item5PinnedBranchEquiv_symm_translate a pivot owner z x u
  have he := Item5BranchPlacementLabel.probe_word_translate p.2 p₀.2 hs
  have hv := item5BranchAddressAt_restore pivot owner z x u h c k
  have hl : l = l₀ := by
    funext j
    have hj := congrArg (fun p : JetLeg × Pt => p.1) (hf (Fin.natAdd (q + q) j))
    exact hj
  have hy : y = fun j => y₀ j + u := by
    funext j
    have hj := congrArg (fun p : JetLeg × Pt => p.2) (hf (Fin.natAdd (q + q) j))
    exact hj
  rw [hl]
  exact Item5CenteredAddress.requestTable_congr (D := D) (v₀.translateWord u) v he.symm hv.symm
    H H' Γ Γ' mask l₀ hy.symm i

end TiltedIsing.Impl.RG.Packet3
