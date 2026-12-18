-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderCovariance
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry
import TiltedIsing.Impl.Transfer.InterfaceDecoderMeasurable
import Mathlib.Tactic

/-! # Physical rerooting of the complete joint interface configuration

The horizontal anchor acts on all the records of the joint sample, as
in the proof of Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped Classical

/-- The proper horizontal section on the actual joint carrier. -/
def interfaceJointPalmSection : Set InterfaceJointLimitConfiguration :=
  {x | InterfaceBaseValid x.2 ∧ interfaceInv x.2 ∈ physicalPalmSection}

/-- A joint sample with a well-defined physical anchor and horizontal root. -/
abbrev InterfaceJointPalmSample := {x // x ∈ interfaceJointPalmSection}

theorem measurableSet_interfaceJointPalmSection : MeasurableSet interfaceJointPalmSection :=
  (measurableSet_interfaceBaseValid.preimage measurable_snd).inter
    (physicalPalmSection_measurable.preimage measurable_interfaceInvConfig)

/-- The section's anchor in diagonal coordinates. -/
noncomputable def interfaceJointPalmAnchor (v : HexCoord) (x : InterfaceJointPalmSample) : HexCoord :=
  physicalHorizontalAnchor (interfaceInv x.1.2) (v + (1, 1))

/-- The geometric anchor equals the one read from the decoded reference. -/
theorem interfaceJointPalmAnchor_eq (v : HexCoord) (x : InterfaceJointPalmSample) :
    interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceDecode x.1).reference) v =
      interfaceJointPalmAnchor v x := by
  let M := interfaceInv x.1.2
  have hends := (matchingSurface_graph_iff_vertical_ends M).mp x.2.2.1
  have hbase : interfaceBlackOrientationField M = x.1.2 :=
    interfaceBlackOrientationField_interfaceInv x.2.1
  have href : (interfaceDecode x.1).reference = fun c => matchingSurface M (c + (1, 1, 1)) := by
    funext c
    have hr := interfaceDecRef_blackOrientationField M c
    change interfaceDecRef (interfaceBlackOrientationField M) c = _ at hr
    rw [hbase] at hr
    exact hr
  rw [href]
  unfold interfaceColumnAnchorSite interfaceJointPalmAnchor physicalHorizontalAnchor
  rw [columnHeight_translate_one _ hends]
  change _ = (v.1 + 1 - TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)),
    v.2 + 1 - TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)))
  ext <;> simp <;> ring

theorem measurable_interfaceJointPalmAnchor (v : HexCoord) :
    Measurable (interfaceJointPalmAnchor v) := by
  let k : InterfaceJointPalmSample → ℤ :=
    fun x => TiltedIsing.columnHeight (interfaceDecode x.1).reference v
  have hk : Measurable k :=
    (measurable_columnHeight_cube v).comp
      (measurable_interfacePhysicalHistory_reference.comp
        (measurable_interfaceDecode.comp measurable_subtype_coe))
  have he : interfaceJointPalmAnchor v = fun x => (v.1 - k x, v.2 - k x) :=
    funext fun x => (interfaceJointPalmAnchor_eq v x).symm
  rw [he]
  exact (measurable_const.sub hk).prodMk (measurable_const.sub hk)

/-- At the anchor, the joint shift reroots its base matching by the physical
translation. -/
theorem interfaceJointPalmAnchor_matching (v : HexCoord) (x : InterfaceJointPalmSample) :
    interfaceInv (interfaceJointLimitShift (interfaceJointPalmAnchor v x) x.1).2 =
      physicalRerootMatching (interfaceInv x.1.2) v := by
  change interfaceInv (fun z => x.1.2 (z + interfaceJointPalmAnchor v x)) = _
  rw [← translatePlaneMatching_interfaceInv x.2.1, physicalRerootMatching,
    physicalHorizontalAnchor_root _ x.2.2.1 x.2.2.2]
  simp [interfaceJointPalmAnchor]

/-- Physical translation and rerooting, retaining the complete group records. -/
noncomputable def interfaceJointPalmShift (v : HexCoord) (x : InterfaceJointPalmSample) :
    InterfaceJointPalmSample :=
  ⟨interfaceJointLimitShift (interfaceJointPalmAnchor v x) x.1,
    interfaceBaseValid_shift x.2.1 _, by
      rw [interfaceJointPalmAnchor_matching]
      exact physicalPalmSection_reroot_stable _ x.2.2 v⟩

theorem measurable_interfaceJointPalmShift (v : HexCoord) :
    Measurable (interfaceJointPalmShift v) := by
  have hs : Measurable (fun p : HexCoord × InterfaceJointLimitConfiguration =>
      interfaceJointLimitShift p.1 p.2) :=
    measurable_from_prod_countable_right measurable_interfaceJointLimitShift
  exact (hs.comp ((measurable_interfaceJointPalmAnchor v).prodMk
    measurable_subtype_coe)).subtype_mk

/-- Rerooting at the origin leaves the joint sample fixed. -/
theorem interfaceJointPalmShift_zero (x : InterfaceJointPalmSample) :
    interfaceJointPalmShift 0 x = x := by
  apply Subtype.ext
  have h : interfaceJointPalmAnchor 0 x = 0 := by
    simpa [interfaceJointPalmAnchor] using
      physicalHorizontalAnchor_root _ x.2.2.1 x.2.2.2
  change interfaceJointLimitShift (interfaceJointPalmAnchor 0 x) x.1 = x.1
  simp [h, interfaceJointLimitShift]

/-- The anchor cocycle gives the physical group law on the full joint sample. -/
theorem interfaceJointPalmShift_add (v w : HexCoord) (x : InterfaceJointPalmSample) :
    interfaceJointPalmShift v (interfaceJointPalmShift w x) =
      interfaceJointPalmShift (v + w) x := by
  have h : interfaceJointPalmAnchor v (interfaceJointPalmShift w x) =
      interfaceJointPalmAnchor (v + w) x - interfaceJointPalmAnchor w x := by
    change physicalHorizontalAnchor
      (interfaceInv (interfaceJointLimitShift (interfaceJointPalmAnchor w x) x.1).2)
      (v + (1, 1)) = _
    rw [interfaceJointPalmAnchor_matching, physicalHorizontalAnchor_reroot _ w v
      x.2.2.1 x.2.2.2]
    rfl
  have hsum : interfaceJointPalmAnchor v (interfaceJointPalmShift w x) +
      interfaceJointPalmAnchor w x = interfaceJointPalmAnchor (v + w) x := by
    rw [h, sub_add_cancel]
  apply Subtype.ext
  change interfaceJointLimitShift (interfaceJointPalmAnchor v (interfaceJointPalmShift w x))
      (interfaceJointLimitShift (interfaceJointPalmAnchor w x) x.1) =
      interfaceJointLimitShift (interfaceJointPalmAnchor (v + w) x) x.1
  simp only [interfaceJointLimitShift, add_assoc, hsum]

/-- The full Palm translation is a measurable equivalence. -/
noncomputable def interfaceJointPalmEquiv (v : HexCoord) :
    InterfaceJointPalmSample ≃ᵐ InterfaceJointPalmSample where
  toFun := interfaceJointPalmShift v
  invFun := interfaceJointPalmShift (-v)
  left_inv x := by rw [interfaceJointPalmShift_add, neg_add_cancel, interfaceJointPalmShift_zero]
  right_inv x := by rw [interfaceJointPalmShift_add, add_neg_cancel, interfaceJointPalmShift_zero]
  measurable_toFun := measurable_interfaceJointPalmShift v
  measurable_invFun := measurable_interfaceJointPalmShift (-v)

/-- Restricted diagonal orbits coincide with the physical Palm orbits,
including the surface records. -/
theorem interfaceJointPalm_orbits (x y : InterfaceJointPalmSample) :
    (∃ k : HexCoord, interfaceJointLimitShift k x.1 = y.1) ↔
      ∃ v : HexCoord, interfaceJointPalmShift v x = y := by
  constructor
  · rintro ⟨k, hk⟩
    have hm : translatePlaneMatching (-k) (interfaceInv x.1.2) = interfaceInv y.1.2 := by
      rw [translatePlaneMatching_interfaceInv x.2.1 k]
      exact congrArg (fun z : InterfaceJointLimitConfiguration => interfaceInv z.2) hk
    have hroot : (interfaceInv x.1.2).val (blackVertex k) = 2 := by
      have hy := y.2.2.2
      rw [← hm] at hy
      simpa [translatePlaneMatching, translateHex, blackVertex] using hy
    obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective _ x.2.2.1 k hroot
    refine ⟨z - (1, 1), Subtype.ext ?_⟩
    change interfaceJointLimitShift (physicalHorizontalAnchor (interfaceInv x.1.2)
      (z - (1, 1) + (1, 1))) x.1 = y.1
    rw [sub_add_cancel, hz]
    exact hk
  · rintro ⟨v, hv⟩
    exact ⟨interfaceJointPalmAnchor v x, congrArg Subtype.val hv⟩

end TiltedIsing.Impl.Transfer
end
