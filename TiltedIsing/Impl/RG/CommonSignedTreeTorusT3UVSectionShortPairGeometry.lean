-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionLineMarks
import Mathlib.Tactic

/-! # Quarter-systole distances for all pairs of slots in a short field history

Re-rooting the tuple history at the owner of one slot bounds the shortest lift of any other slot
by the internal primitive lengths and the selected-line length. The original root-based owners
differ by less than half the systole, so their difference is already the shortest representative.
This extends the quarter-systole line and residual hypotheses to every pair of slots.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- A short native field history has every pair of slot owners at mode-coordinate distance below
one quarter of the systole. The statement is for arbitrary slots, so it applies to both selected
line pairs and residual-column pairs at every positive external degree. -/
theorem uvSectionFieldLength_slotSite_owners_modeDist_lt_of_quarter
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {k d : ℕ}
    (D : RGAdmissible Ξ) (hT : T ∈ D.tori) (root : HexCoord) (σ : Equiv.Perm (Fin d))
    (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d)
    {L : ℝ} (hL : uvSectionFieldLength D hT root σ h = some L)
    (hshort : L < vacuumTreeSystole T / 4)
    (s s' : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords h.val.1)))) :
    let x := uvSectionOwners T root (uvNativeSlotSite h.val.1 s).1
    let y := uvSectionOwners T root (uvNativeSlotSite h.val.1 s').1
    momentumNorm ((torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y).1,
      (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y).2) <
        vacuumTreeSystole T / 4 := by
  classical
  dsimp only
  let P := h.val.1
  let t := uvFieldHistoryTree h
  let z₀ := uvNativeSlotSite P s
  let z₁ := uvNativeSlotSite P s'
  let x₀ := uvSectionOwners T root z₀.1
  let x₁ := uvSectionOwners T root z₁.1
  have hlength := hL
  unfold uvSectionFieldLength at hlength
  dsimp only at hlength
  split_ifs at hlength with hregular
  · have htotal :
        (∑ i : Fin (k + 1), (uvNativeUnaryPrimitiveLength D hT (P i)).getD 0) +
          t.selectedLength + uvSectionRootLegDisplacement T root σ h + 1 = L :=
      Option.some.inj hlength
    have hroot : 0 ≤ uvSectionRootLegDisplacement T root σ h :=
      uvSectionRootLegDisplacement_nonneg T root σ h
    have hbudget :
        (∑ i : Fin (k + 1), (uvNativeUnaryPrimitiveLength D hT (P i)).getD 0) +
          t.selectedLength ≤ L - 1 := by
      linarith
    have horig := uvSectionFieldLength_slotSite_owners_sub_le D hT root σ h e hd hL s s'
    have hhalf : momentumNorm (rgIntegerDisplacement (x₁ - x₀)) < vacuumTreeSystole T / 2 := by
      have hnorm : momentumNorm (rgIntegerDisplacement (x₀ - x₁)) ≤ 2 * (L - 1) := by
        simpa only [P, z₀, z₁, x₀, x₁] using horig
      have hneg : momentumNorm (rgIntegerDisplacement (x₁ - x₀)) =
          momentumNorm (rgIntegerDisplacement (x₀ - x₁)) := by
        have heq : rgIntegerDisplacement (x₁ - x₀) = -rgIntegerDisplacement (x₀ - x₁) := by
          simp only [rgIntegerDisplacement_sub']
          abel
        rw [heq, uvMomentumNorm_neg]
      rw [hneg]
      linarith
    have hslot₀ : z₀ ∈ torusFirstTreesInputSupport (P
        ((firstTreeInputWordFamily (physicalTorusOuterWords P)).owner s)) :=
      uvNativeSlotSite_mem s
    have hslot₁ : z₁ ∈ torusFirstTreesInputSupport (P
        ((firstTreeInputWordFamily (physicalTorusOuterWords P)).owner s')) :=
      uvNativeSlotSite_mem s'
    have hnew :
        uvSectionOwnerDist T x₀ z₁.1 ≤
          uvSectionOwnerDist T x₀ z₀.1 +
            (∑ i : Fin (k + 1), (uvNativeUnaryPrimitiveLength D hT (P i)).getD 0) +
              t.selectedLength :=
      UVNativeTupleHistory.ownerDist_le_of_mem_support D hT x₀ t hregular hslot₀ hslot₁
    have hproj₀ : (x₀ : X[T]) = z₀.1 := by
      simpa only [x₀, uvSectionOwners] using physicalT3_uvMatchedSiteLift_project T root z₀.1
    have hnew0 : uvSectionOwnerDist T x₀ z₀.1 = 0 := by
      apply le_antisymm
      · calc
          uvSectionOwnerDist T x₀ z₀.1 ≤
              momentumNorm (rgIntegerDisplacement (x₀ - x₀)) :=
            uvSectionOwnerDist_le_of_lift T x₀ x₀ z₀.1 hproj₀
          _ = 0 := by simp [rgIntegerDisplacement, momentumNorm]
      · exact uvSectionOwnerDist_nonneg T x₀ z₀.1
    have hnewlt : uvSectionOwnerDist T x₀ z₁.1 < vacuumTreeSystole T / 4 := by
      have hnew' : uvSectionOwnerDist T x₀ z₁.1 ≤
          (∑ i : Fin (k + 1), (uvNativeUnaryPrimitiveLength D hT (P i)).getD 0) +
            t.selectedLength := by
        simpa only [hnew0, zero_add] using hnew
      have hle : uvSectionOwnerDist T x₀ z₁.1 ≤ L - 1 := hnew'.trans hbudget
      linarith
    have hproj₁ : (x₁ : X[T]) = z₁.1 := by
      simpa only [x₁, uvSectionOwners] using physicalT3_uvMatchedSiteLift_project T root z₁.1
    have harg : z₁.1 - (x₀ : X[T]) = ((x₁ - x₀ : HexCoord) : X[T]) := by
      rw [QuotientAddGroup.mk_sub, hproj₁, hproj₀]
    have hshortRep : 2 * momentumNorm (rgIntegerDisplacement (x₁ - x₀)) <
        vacuumTreeSystole T := by linarith
    have hmin := finiteVolumeJetShortestLift_eq_of_short (rgPeriodLattice T.basis)
      (vacuumTreeSystole T) (vacuumTreeSystole_spec T).2 (x₁ - x₀) hshortRep
    have howner : uvSectionOwners T x₀ z₁.1 = x₁ := by
      have hsection := uvSectionOwners_sub_root T x₀ z₁.1
      rw [harg, hmin] at hsection
      have : uvSectionOwners T x₀ z₁.1 - x₀ = x₁ - x₀ := hsection
      calc
        uvSectionOwners T x₀ z₁.1 = (uvSectionOwners T x₀ z₁.1 - x₀) + x₀ := by abel
        _ = (x₁ - x₀) + x₀ := by rw [this]
        _ = x₁ := by abel
    have hdist : momentumNorm (rgIntegerDisplacement (x₁ - x₀)) <
        vacuumTreeSystole T / 4 := by
      have : uvSectionOwnerDist T x₀ z₁.1 < vacuumTreeSystole T / 4 := hnewlt
      simpa only [uvSectionOwnerDist, howner] using this
    have hmode := uvSection_modeNorm_eq x₀ x₁
    have hneg : momentumNorm (rgIntegerDisplacement (x₀ - x₁)) =
        momentumNorm (rgIntegerDisplacement (x₁ - x₀)) := by
      have heq : rgIntegerDisplacement (x₀ - x₁) = -rgIntegerDisplacement (x₁ - x₀) := by
        simp only [rgIntegerDisplacement_sub']
        abel
      rw [heq, uvMomentumNorm_neg]
    rw [hmode, hneg]
    exact hdist

end TiltedIsing.Impl.RG.Packet3
