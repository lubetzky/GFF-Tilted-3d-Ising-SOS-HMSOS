-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeForestIncidence

/-! # Multidegrees on the native forest sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Selecting an ordinary tag multidegree commutes with the original
forest-section reindexing. Every selected tuple retains all of its
balanced masks, trees, and deletion addresses. -/
theorem UVQuotientCutoff.sum_taggedNativeWordHistory_eq_forestSections
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {ι : Type*} [DecidableEq ι]
    (F : UVQuotientCutoff T E) (tag : TorusFirstTreesInput T J[T,E] → ι)
    (k : ↥F.orders) (q : ℕ) (α : Option ι →₀ ℕ) (row : UVNativeWordHistory F k q → ℂ) :
    (∑ h : UVNativeWordHistory F k q,
      if physicalT3ChildTagCount (some ∘ tag ∘ h.val.1) = α then row h else 0) =
      ∑ a : UVNativeForestSection F k q,
        if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
          ∑ s : UVNativeForestSectionHistories a, row (a.history s)
        else 0 := by
  let tested (h : UVNativeWordHistory F k q) :=
    if physicalT3ChildTagCount (some ∘ tag ∘ h.val.1) = α then row h else 0
  change ∑ h, tested h = _
  rw [F.sum_nativeWordHistory_eq_forestSections k q tested]
  apply Finset.sum_congr rfl
  intro a _
  have htag (s : UVNativeForestSectionHistories a) :
      (a.history s).val.1 = a.1.val := rfl
  simp only [tested, htag]
  split_ifs <;> simp only [Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
