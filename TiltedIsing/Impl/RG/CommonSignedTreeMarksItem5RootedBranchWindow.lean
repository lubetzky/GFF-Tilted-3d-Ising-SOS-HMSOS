-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredDescent

/-! # The original marked branch gate in rooted source coordinates -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

/-- Read a marked centered address from a complete field and source
placement. Internal centers and retained fields still occupy their
original slots. -/
def item5BranchAddressAt {r q n m : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (owner : Fin (m + 1) → Fin (r + 1)) {u : Pt}
    (p : (Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m u)
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (mark : Item5WickMark h) :
    Item5CenteredAddress a (List.ofFn p.2.val) :=
  ⟨fun k => owner (Fin.cast List.length_ofFn k), h, p.1 ∘ Fin.castAdd n, fun i _ => c i, mark⟩

/-- The complete placement used by the marked row gives exactly the
original ordered child request at that placement. -/
theorem item5BranchAddressAt_childSlot {r q n m : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (owner : Fin (m + 1) → Fin (r + 1)) {u : Pt}
    (p : (Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m u)
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (mark : Item5WickMark h)
    (i : Fin (r + 1)) :
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    (item5BranchAddressAt owner p h c mark).childSlot l x i =
      item5PinnedBranchChildRequest a owner p i := by
  intro l x
  have hp : jetKernelOneStepOccurrences (p.1 ∘ Fin.castAdd n) l x = p.1 := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact Fin.append_left _ _ i
    · exact (Fin.append_right _ _ i).trans (Prod.mk.eta)
  unfold Item5CenteredAddress.childSlot item5PinnedBranchChildRequest
  dsimp only [item5BranchAddressAt]
  rw [hp]

/-- Reindex the actual branch window by the child placements. The
original internal center gate persists and each component is tested
on its own restored ordered request. -/
theorem item5BranchAddressAt_rooted_mem_window {r q n m : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (j : ℕ) (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (mark : Item5WickMark h) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    item5BranchAddressAt owner p h c mark ∈
        Item5CenteredAddress.window Z (Item5CenteredState.selection D j) ↔
      p.1 ∘ Fin.castAdd n ∈ Z ∧
        ∀ i, c i ∈ Item5CenteredState.selection D j
          (item5RootedBranchChildRequest a pivot owner u z x i).word := by
  intro p
  rw [Item5CenteredAddress.mem_window]
  change p.1 ∘ Fin.castAdd n ∈ Z ∧
      (∀ i, c i ∈ Item5CenteredState.selection D j (item5PinnedBranchChildRequest a owner p i).word) ↔ _
  have hslot (i : Fin (r + 1)) :
      item5PinnedBranchChildRequest a owner p i = item5RootedBranchChildRequest a pivot owner u z x i :=
    item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i
  simp only [hslot]

end TiltedIsing.Impl.RG.Packet3
