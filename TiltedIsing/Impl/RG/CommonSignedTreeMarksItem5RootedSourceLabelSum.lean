-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourcePins

/-! # Group source-pinned predecessor envelopes by their complete child labels -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At a nonempty ordered allocation the relative child labels and
positions are independent coordinates. This equality keeps the color
mask and all recursive occurrences in the sum. -/
theorem item5BranchChildSourceSlot_tsum_mask_eq_labelSum
    {r N m o n : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (i : Fin r)
    (ho : (item5AllocationSlots owner i).length = o + 1) (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily)
    (B : (Σ p : Item5RelativeSourceSlot o, (A (p.atAnchor 0)).Ix) → ENNReal)
    (mask : (Fin (n + 2) → JetLeg) → Prop) :
    let slot := item5BranchChildSourceSlot a pivot owner i ho hn
    let mass (p : Item5RelativeSourceSlot o) := ∑' t : (A (p.atAnchor 0)).Ix, B ⟨p, t⟩
    (∑' z, if mask (slot z).2.2 then mass (slot z) else 0) =
      ∑ l, if mask l then ∑' p : Item5SourcePlacement (n + 2) o 0, mass ⟨n, p, l⟩ else 0 := by
  intro slot mass
  let F := Fin (n + 2)
  let E := (item5BranchChildSourceEquiv (L := JetLeg) a pivot owner i ho).trans
    ((Equiv.prodCongr (Equiv.arrowCongr (finCongr hn) (Equiv.refl (JetLeg × Pt)))
      (Equiv.refl (Item5PinnedSources o 0))).trans
      ((Equiv.prodCongr (Equiv.arrowProdEquivProdArrow F (fun _ => JetLeg) (fun _ => Pt))
        (Equiv.refl (Item5PinnedSources o 0))).trans (Equiv.prodAssoc _ _ _)))
  let f (v : (F → JetLeg) × Item5SourcePlacement (n + 2) o 0) :=
    if mask v.1 then mass ⟨n, v.2, v.1⟩ else 0
  have hslot (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) :
      slot z = ⟨n, (E z).2, (E z).1⟩ := rfl
  calc
    _ = ∑' z, f (E z) := tsum_congr fun z => by
      change (if mask (E z).1 then mass (slot z) else 0) = f (E z)
      exact congrArg (fun u => if mask (E z).1 then u else 0) (congrArg mass (hslot z))
    _ = ∑' v, f v := E.tsum_eq f
    _ = ∑' l, ∑' p, f (l, p) := ENNReal.tsum_prod'
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : mask l <;> simp only [f, hl, ite_true, ite_false, tsum_zero]

/-- The sum of all degree-and-label slices of a single predecessor
majorant is its original occurrence mass. In particular the
majorants used in different canonical colors draw on one budget
over the child degrees and labels. -/
theorem item5RelativeSourceSlot_tsum_labelSum_eq {o : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (B : (Σ p : Item5RelativeSourceSlot o, (A (p.atAnchor 0)).Ix) → ENNReal) :
    (∑' n : ℕ, ∑ l : Fin (n + 2) → JetLeg,
      ∑' p : Item5SourcePlacement (n + 2) o 0,
        ∑' t : (A (Item5RelativeSourceSlot.atAnchor (⟨n, p, l⟩ : Item5RelativeSourceSlot o) 0)).Ix,
          B ⟨⟨n, p, l⟩, t⟩) =
      ∑' t, B t := by
  let mass (p : Item5RelativeSourceSlot o) := ∑' t : (A (p.atAnchor 0)).Ix, B ⟨p, t⟩
  calc
    _ = ∑' n : ℕ, ∑' p : Item5SourcePlacement (n + 2) o 0 × (Fin (n + 2) → JetLeg),
        mass ⟨n, p⟩ := by
      apply tsum_congr
      intro n
      change (∑ l : Fin (n + 2) → JetLeg, ∑' p, mass ⟨n, p, l⟩) = _
      rw [ENNReal.tsum_prod' (f := fun p => mass ⟨n, p⟩), ENNReal.tsum_comm, tsum_fintype]
    _ = ∑' p, mass p := (ENNReal.tsum_sigma' mass).symm
    _ = _ := (ENNReal.tsum_sigma' B).symm

end TiltedIsing.Impl.RG.Packet3
