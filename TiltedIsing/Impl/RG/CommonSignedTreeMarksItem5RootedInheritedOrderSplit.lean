-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFullOrder

/-! # Split the inherited numerical recurrence by the marked source order -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The part of the inherited series in which a source occurrence
lies outside the marked child. The case of an empty marked child
is included. -/
@[expose] noncomputable def inheritedLowerOrderSeries {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    ENNReal :=
  inheritedBranchSeries word hw lam tag (fun r owner k t i =>
    if (item5AllocationSlots owner k).length < m + 1 then B r owner k t i else 0)

/-- Each ordered allocation is either full order or lower order at its
selected marked child. The two numerical series partition the original
one for either tag choice. -/
theorem inheritedBranchSeries_eq_full_add_lower {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    inheritedBranchSeries word hw lam tag B =
      inheritedFullOrderSeries word hw lam tag B + inheritedLowerOrderSeries word hw lam tag B := by
  unfold inheritedFullOrderSeries inheritedLowerOrderSeries inheritedBranchSeries
  simp only [← ENNReal.tsum_add]
  refine tsum_congr fun r => tsum_congr fun owner => tsum_congr fun k => ?_
  have hl : (item5AllocationSlots owner k).length ≤ m + 1 := by
    calc
      _ = Fintype.card {i : Fin (m + 1) // owner i = k} :=
        (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5AllocationSlotsEquiv owner k))
      _ ≤ Fintype.card (Fin (m + 1)) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = _ := Fintype.card_fin _
  obtain h | h := lt_or_eq_of_le hl
  · cases tag <;> simp [h, h.ne, Finset.prod_const, Fintype.card_fin]
  · cases tag <;> simp [h, Finset.prod_const, Fintype.card_fin]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
