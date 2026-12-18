-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedColumns

import all TiltedIsing.Impl.RG.RouteBInheritedColumnReindex
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGrouped
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCoordinates

/-! # The untouched fixed-allocation columns in colour-count order -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

section

variable {D : KernelChart} {m r : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (κ b τ s t : ℝ)

/-- The recursive occurrence tuple of an untouched column at fixed
colour, exterior permutation, channel and rooted placement. -/
noncomputable abbrev Packet9UntouchedCountedColumnIndex
    (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (h : ChannelIx d.family)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) :=
  (((Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot r d)).symm
    (⟨π, owner, h, c, z, x⟩ : Item5UntouchedRootedLabel d.family m (pivot r d))).children X j d).Ix

variable (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (h : ChannelIx d.family) (u : Pt)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (w : Packet9UntouchedCountedColumnIndex X j pivot owner c d π h z x)

/-- The untouched counted column tests the ordered source edges at
their restored absolute positions. -/
@[expose] noncomputable def packet9UntouchedCountedColumnMass : ENNReal :=
  let p := (item5PinnedBranchEquiv d.family (pivot r d) owner u).symm (z, x)
  let v : Item5UntouchedRootedColumn X j m pivot := ⟨r, d, ⟨π, owner, h, c, z, x⟩, w⟩
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  Item5UntouchedRootedColumn.row F W κ b s t u v * ∏ i, ‖A i (p.2.val i)‖ₑ

/-- The grouped and counted columns use the same recursive tuple and
the same tests. The dependent Wick channel stays fixed. -/
theorem packet9_untouchedGroupedColumnMass_eq_counted :
    packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t
      ⟨r, owner, c, d, π, h, z, x, w⟩ u =
      packet9UntouchedCountedColumnMass X j pivot owner c A F κ b τ s t d π h u z x w := by
  let v : Item5UntouchedRootedLabel d.family m (pivot r d) := ⟨π, owner, h, c, z, x⟩
  let col : Item5UntouchedRootedColumn X j m pivot := ⟨r, d, v, w⟩
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have he := packet9_relativeSourceTest_untouchedOriginalColumn X j A d (pivot r d) v u w
  have ht := congrArg (Item5UntouchedRootedColumn.row F W κ b s t u col * ·) he
  have hcol : Item5UntouchedRootedColumn.groupedEquiv X j m pivot
      ⟨r, owner, c, d, π, h, z, x, w⟩ = col := rfl
  let ev (a : Item5UntouchedRootedColumn X j m pivot) :=
    Item5UntouchedRootedColumn.row F W κ b s t u a * packet9RelativeSourceTest A u a.original.1
  have hL := congrArg ev hcol
  delta packet9UntouchedGroupedColumnMass packet9UntouchedCountedColumnMass
  refine hL.trans ?_
  simpa only [ev, Item5UntouchedRootedColumn.original, col, v, W] using ht

/-- Place the entire absolute-anchor sum inside each fixed colour and
channel before applying the untouched colour estimate. -/
theorem packet9_untouchedGroupedColumnSum_eq_counted (O : ENNReal) :
    O * (∑' v : Item5UntouchedRootedColumn.FixedAllocationColumn X j (pivot r) owner c, ∑' a,
      packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t ⟨r, owner, c, v⟩ a) =
      ∑' d : JetKernelOneStepColorDatum (r + 2), ∑ π : Equiv.Perm (Fin d.external), ∑ h : ChannelIx d.family,
        O * ∑' u, ∑' z, ∑' x, ∑' w,
          packet9UntouchedCountedColumnMass X j pivot owner c A F κ b τ s t d π h u z x w := by
  with_reducible
    exact @tsum_dependentColumn_reorder (JetKernelOneStepColorDatum (r + 2)) Pt
      {x : Fin (r + 2) → Pt // x (owner 0) = 0}
      (fun d => Equiv.Perm (Fin d.external)) (fun d => ChannelIx d.family)
      (fun d => ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
      (fun d => inferInstanceAs (Fintype (Equiv.Perm (Fin d.external))))
      (fun d => inferInstanceAs (Fintype (ChannelIx d.family)))
      (Packet9UntouchedCountedColumnIndex X j pivot owner c) O
      (fun v a => packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t ⟨r, owner, c, v⟩ a)
      (packet9UntouchedCountedColumnMass X j pivot owner c A F κ b τ s t)
      (packet9_untouchedGroupedColumnMass_eq_counted X j pivot owner c A F κ b τ s t)

end

end TiltedIsing.Impl.RG.Weak51
end
