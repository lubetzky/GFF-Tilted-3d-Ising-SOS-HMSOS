-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarHistoryReanchor
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapEquiv
public import TiltedIsing.Impl.Sos.PlanarHistoryShiftGraph

/-! # Reanchoring the planar base graph and its footprint pattern -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

namespace InterfaceFinitePlanarHistory

/-- Translation reindexes the actual separated vertical family. -/
def shift_verticalEquiv {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (v : Cube) : ↥H.vertical ≃ ↥(H.shift v).vertical := by
  let f := planarVerticalShift v (planarHistory_state_ends H.lower.finalState 2 (φ.ends 2))
  change ↥H.vertical ≃ ↥(H.vertical.image f)
  refine Equiv.ofBijective (fun d => ⟨f d.1, Finset.mem_image.mpr ⟨d.1, d.2, rfl⟩⟩)
    ⟨?_, ?_⟩
  · intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext c
    have hs := congrFun (congrArg (fun d : ↥(H.vertical.image f) => d.1.1.1) he) (c - v)
    change a.1.1.1 (c - v + v) = b.1.1.1 (c - v + v) at hs
    rwa [sub_add_cancel] at hs
  · rintro ⟨d, hd⟩
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hd
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩

/-- Reindex the base objects while retaining their stage and full support. -/
def shift_baseEquiv {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (v : Cube) : H.BaseObject ≃ (H.shift v).BaseObject :=
  Equiv.sumCongr (planarHistory_shift_graphIso v H.lower).connectedComponentEquiv
    (H.shift_verticalEquiv v)

/-- Every assigned footprint is read in the translated coordinates. -/
theorem shift_assignedFootprint {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (v : Cube) (d : H.BaseObject) :
    (H.shift v).assignedFootprint (H.shift_baseEquiv v d) =
      sosLocalityFaceShift v ⁻¹' H.assignedFootprint d := by
  cases d with
  | inl C => exact planarHistory_shift_componentFootprint v H.lower C
  | inr d =>
    change axisReferenceFootprint 2 (sosLocalitySpinShift v φ.spin)
      (nbhd2 (axisDefectSupport 2 (sosLocalitySpinShift v d.1.1.1)
        (sosLocalitySpinShift v H.lower.finalState.1))) = _
    rw [sosLocalitySpinShift_axisDefectSupport]
    exact sosLocality_axisReferenceFootprint_shift 2 v φ.spin _

/-- The overlap graph on lower components and vertical defects is
invariant under translating the full planar history. -/
def shift_graphIso {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (v : Cube) : H.overlapGraph ≃g (H.shift v).overlapGraph where
  toEquiv := H.shift_baseEquiv v
  map_rel_iff' := by
    intro a b
    change ((H.shift_baseEquiv v a ≠ H.shift_baseEquiv v b) ∧
      ((H.shift v).assignedFootprint (H.shift_baseEquiv v a) ∩
        (H.shift v).assignedFootprint (H.shift_baseEquiv v b)).Nonempty) ↔
      (a ≠ b ∧ (H.assignedFootprint a ∩ H.assignedFootprint b).Nonempty)
    rw [(H.shift_baseEquiv v).injective.ne_iff, H.shift_assignedFootprint, H.shift_assignedFootprint]
    constructor
    · rintro ⟨hne, q, hq⟩
      exact ⟨hne, sosLocalityFaceShift v q, hq⟩
    · rintro ⟨hne, q, hq⟩
      refine ⟨hne, (sosLocalityFaceShift v).symm q, ?_⟩
      simpa only [Set.mem_inter_iff, Set.mem_preimage, Equiv.apply_symm_apply] using hq

end InterfaceFinitePlanarHistory

/-- Translate a history and its complete lower and vertical footprint
pattern together. -/
def interfacePlanarPatternHistory_shift {φ : PlanarFootprintReference}
    {P : Set OrientedReferenceFace} (H : InterfacePlanarPatternHistory φ P) (v : Cube) :
    InterfacePlanarPatternHistory (planarHistory_referenceShift v φ)
      (sosLocalityFaceShift v ⁻¹' P) := by
  refine ⟨H.1.shift v, ?_, ?_⟩
  · intro d
    obtain ⟨a, rfl⟩ := (planarHistory_shift_defectEquiv v H.1.lower).surjective d
    change (H.1.lower.shift v).assignedFootprint
      (planarHistory_shift_defectEquiv v H.1.lower a) ⊆ _
    rw [planarHistory_shift_assignedFootprint]
    exact Set.preimage_mono (H.2.1 a)
  · intro d
    obtain ⟨a, rfl⟩ := (H.1.shift_verticalEquiv v).surjective d
    change (H.1.shift v).assignedFootprint (H.1.shift_baseEquiv v (.inr a)) ⊆ _
    rw [InterfaceFinitePlanarHistory.shift_assignedFootprint]
    exact Set.preimage_mono (H.2.2 a)

end
end TiltedIsing.Impl.Interface
