-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOccurrence

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOccurrence
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # The predecessor envelope on a restored branch occurrence -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

/-- The restored recursive occurrence has its original gated mass in the
predecessor envelope. The absolute weight uses this child's first source
pin; the index of the envelope is independent of the parent placement. -/
theorem item5RootedBranchInheritedSourceEquiv_mass_eq {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let v := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    let W := v.weight κ b s t y
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let E := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn A T u z x
    ∀ h : (A (v.atAnchor 0)).Ix,
      trimOccurrenceMass (A S) F w W (E h) =
        item5RelativeOccurrenceRow A (T o) F w κ b s t y ⟨v, h⟩ := by
  intro v y W S E h
  have hS : S = v.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot a pivot owner i ho hn u z x)
  let K := T o y v h
  have hE : HEq (E h) K := by
    change HEq (cast (congrArg (fun s => (A s).Ix) hS.symm) K) K
    exact cast_heq _ _
  have hmass : trimOccurrenceMass (A S) F w W (E h) =
      trimOccurrenceMass (A (v.atAnchor y)) F w W K :=
    Item5CenteredAddress.trimOccurrenceMass_eq_of_heq (congrArg A hS) F w W hE
  exact hmass

end TiltedIsing.Impl.RG.Packet3
