-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdAssignedMask
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerChanges
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWallMask

/-! # Joint third-stage assignment and changed-cube copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The third-stage base assignment of each assembled destination owner is
the quotient of the translated assignment on the same common diagonal lift.
The same owner bijection preserves changed cubes on that lift (§3.3.3 [`sec:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_thirdAssignedMasks_with_changes
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects,
        AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e ∧
        ∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
          (cylOrientedFace G '' cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower
            X.history.verticalDefects (.inr d))
          (cylOrientedFace G' '' cylLiftFirstInterfaceBaseAssignedFootprint Y.history.lower
            Y.history.verticalDefects (.inr (e d))) := by
  intro S' G' a b A B W
  obtain ⟨Y, _, hI, e, hmask⟩ :=
    auxiliaryLiftFirst_historyCopy_thirdOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  let h := fun z => charge (axisDefectSupport.axisFiber 2 φ z)
  have hg : AxisHeightGraph 2 φ h := axisHeightGraph_of_antitone 2 φ
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2)
    (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S h₃M))
  have hψ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S') 2
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + (A - B)) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  obtain ⟨Z, _, _, hIZ, _, _, E, hE⟩ :=
    auxiliaryLiftFirst_historyCopy_ownerChanges X P hP root hM hW N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  have changes : AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e := by
    apply liftFirst_changedOwnerCopy_of_representatives Y.history.verticalSeparated e hE
    intro d
    obtain ⟨r, hr, hd⟩ := auxiliaryLiftFirst_thirdOwner_haveRoot_on_lift X P hP root hW d
    have hr' : r ∈ axisDefectSupport 2 d.val.configuration X.history.lower.finalSurface :=
      d.val.supportLiftEq.symm ▸ hr
    rw [axisDefectSupport_eq_changedCube_image] at hr'
    obtain ⟨c, hc, hcr⟩ := hr'
    have hchange : X.history.interface c ≠ X.history.lower.finalSurface c := by
      rw [X.history.interfaceIsPatch]
      exact cyl_patch_changed_spin_of_member X.history.verticalDefects X.history.verticalSeparated
        d.val d.property c hc
    have hkc : r ∈ cylLiftedSupportComponent G 2 d.val.support r := ⟨hr, .refl⟩
    refine ⟨c, hd.2 c (hcr.symm ▸ hkc) hchange, hc, ?_⟩
    obtain ⟨hK, _⟩ := hmask d r hr hd 0
    let t := A - B
    let z := r + axisPlanePoint 2 t
    have hz : z ∈ cylLiftedSupportComponent G' 2 (e d).val.support z := by
      change cylLiftedSupportComponent G' 2 (e d).val.support
        (r + axisPlanePoint 2 (t + G' 0)) = _ at hK
      rw [map_zero, add_zero] at hK
      rw [hK]
      change r + axisPlanePoint 2 t - axisPlanePoint 2 (t + G' 0) ∈
        cylLiftedSupportComponent G 2 d.val.support r
      rw [map_zero, add_zero, add_sub_cancel_right]
      exact ⟨hr, .refl⟩
    change axisProjection 2 c = r at hcr
    change axisProjection 2 (c + t) ∈ _
    rw [map_add, hcr]
    exact hz.1
  refine ⟨Y, hI, e, changes, ?_⟩
  intro d
  obtain ⟨r, hr, hd⟩ := auxiliaryLiftFirst_thirdOwner_haveRoot_on_lift X P hP root hW d
  have hf := auxiliaryLiftFirst_thirdAssignedMask_anchored X P root hW h₃M d r hr hd.1
  obtain ⟨hK, _⟩ := hmask d r hr hd 0
  let t := A - B
  let z := r + axisPlanePoint 2 t
  let K := cylLiftedSupportComponent G 2 d.val.support r
  have hk : cylLiftedSupportComponent G' 2 (e d).val.support z =
      {x | x - axisPlanePoint 2 t ∈ K} := by
    change cylLiftedSupportComponent G' 2 (e d).val.support
      (r + axisPlanePoint 2 (t + G' 0)) = _ at hK
    rw [map_zero, add_zero] at hK
    simpa only [auxiliaryLiftFirstThirdSupportPiece, map_zero, add_zero] using hK
  have hz : z ∈ cylAxisSupportLift G' 2 (e d).val.support := by
    have hzK : z ∈ cylLiftedSupportComponent G' 2 (e d).val.support z := by
      rw [hk]
      change r + axisPlanePoint 2 t - axisPlanePoint 2 t ∈ K
      rw [add_sub_cancel_right]
      exact ⟨hr, .refl⟩
    exact hzK.1
  have he := liftFirstShiftedMask_eq_of_anchoredColumnDots 2 φ ψ h hg hψ t (nbhd2 K) refCopy hf
  refine ⟨_, hf, cylLiftFirstFaces_image_eq G 2 φ (auxiliaryReference_periodic S) d.val.connected hr, ?_⟩
  change cylOrientedFace G' '' cylLiftFirstFaces G' 2 ψ (e d).val.support =
    cylOrientedFace G' '' (orientedFaceShift t '' cylLiftFirstComponentFaces G 2 φ d.val.support r)
  rw [cylLiftFirstFaces_image_eq G' 2 ψ (auxiliaryReference_periodic S') (e d).val.connected hz]
  change cylOrientedFace G' '' axisReferenceFootprint 2 ψ
    (nbhd2 (cylLiftedSupportComponent G' 2 (e d).val.support z)) =
    cylOrientedFace G' '' (orientedFaceShift t '' axisReferenceFootprint 2 φ (nbhd2 K))
  rw [hk, nbhd2_translate, he]

end TiltedIsing.Impl.RG
