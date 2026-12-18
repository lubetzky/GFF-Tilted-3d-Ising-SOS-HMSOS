-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourcePins

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedSourceEnvelope

/-! # The child cover on the relative request of a rooted branch -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The cover of the allocated child in the parent count is the cover of
the actual recursive request, with every field and source slot carried
by the parent placement. -/
theorem item5_rootedBranch_childCover_eq {r q n m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (i : Fin (r + 1)) (s : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let f := fun k : Fin e.length => owner (Fin.cast List.length_ofFn k)
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ e.get) f i =
      wickSpatialSites s S.endpointPositions := by
  intro p e f S
  have hS : item5PinnedBranchChildRequest a owner p i = S :=
    item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i
  rw [← hS]
  exact item5_childSites_eq_subword a s (Prod.snd ∘ p.1) e f i

/-- Restoring the relative child weight gives its degree factorial,
engineering and jet factors, followed by the very same cover used in the
parent. No factor for the child cover is left to pay in the channel. -/
theorem item5_rootedBranch_positiveChild_weight_eq {r q n m o d : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = d + 2)
    (κ b s t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let f := fun k : Fin e.length => owner (Fin.cast List.length_ofFn k)
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let V := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let v := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    V.weight κ b s t v =
      ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
        t ^ (-engineeringDimension S.degree S.word.length) * t ^ jetWordOrder S.legs) *
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ e.get) f i))) := by
  intro p e f S V v
  have hS : S = V.atAnchor v := by
    exact (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot a pivot owner i ho hn u z x)
  let R := item5TranslateSourcePlacement (V.1 + 2) o 0 v V.2.1
  let hd : (V.1 + 2) + (List.ofFn R.2.val).length = (V.1 + 2) + (o + 1) :=
    congrArg ((V.1 + 2) + ·) List.length_ofFn
  have hpos (j : Fin ((V.1 + 2) + (List.ofFn R.2.val).length)) :
      Fin.append R.1 (anchor ∘ (List.ofFn R.2.val).get) j =
        Fin.append R.1 (anchor ∘ R.2.val) (Fin.cast hd j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left, Fin.cast_castAdd_right, Fin.append_left]
    · rw [Fin.append_right, Fin.cast_natAdd_right, Fin.append_right, Function.comp_apply, List.get_ofFn]
      rfl
  have hcover : wickSpatialSites s (V.atAnchor v).endpointPositions =
      wickSpatialSites s (Fin.append R.1 (anchor ∘ R.2.val)) := by
    change wickSpatialSites s (Fin.append R.1 (anchor ∘ (List.ofFn R.2.val).get)) = _
    unfold wickSpatialSites
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hpos]
    exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast hd j, hj⟩,
      fun ⟨j, hj⟩ => ⟨Fin.cast hd.symm j, by simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj⟩⟩
  have hs : item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ e.get) f i =
      wickSpatialSites s (Fin.append R.1 (anchor ∘ R.2.val)) :=
    (item5_rootedBranch_childCover_eq a pivot owner u z x i s).trans
      ((congrArg (fun Q : Item5RemainderSlot => wickSpatialSites s Q.endpointPositions) hS).trans hcover)
  rw [hs, hS, ← ENNReal.ofReal_mul (by positivity)]
  simp only [Item5RelativeSourceSlot.weight, Item5RelativeSourceSlot.atAnchor, List.length_ofFn, R]

end TiltedIsing.Impl.RG.Packet3
