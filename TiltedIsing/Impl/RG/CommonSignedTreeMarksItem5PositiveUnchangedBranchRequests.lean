-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGrouped
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorWeight

/-! # The ordered child queries on a restored untouched branch -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

variable {r m : ℕ}

/-- Recover the common coordinate geometry for use by the existing
rooted probe and engineering-weight identities. -/
def geometry {q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {pivot : (i : Fin (r + 1)) → Fin (a.words i).length}
    (v : Item5UntouchedRootedLabel a m pivot) : Item5BranchRootedLabel a m pivot :=
  (v.1, ⟨v.2.1, v.2.2.1, (v.2.2.2.1, .inl 0), v.2.2.2.2⟩)

/-- Restore the untouched exterior probe at its actual absolute anchor.
The relative child positions and the exterior permutation remain fixed. -/
theorem probeSlot_translate (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    p.geometry.probeSlot = p₀.geometry.probeSlot.translateSources u :=
  Item5BranchPlacementLabel.rooted_probeSlot_translate d pivot v.geometry u

/-- At the restored exterior probe the untouched child reads its own
ordered word and slots, with the original source allocation. -/
theorem childSlot_eq (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let s := p.geometry.probeSlot
    (p.fieldAddress d).2.childSlot s.legs s.positions i =
      item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i := by
  intro p s
  let positions := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  have h := item5BranchAddressAt_childSlot v.2.1 positions v.2.2.1 v.2.2.2.1 (.inl 0) i
  have h' := item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i
  exact h.trans h'

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
