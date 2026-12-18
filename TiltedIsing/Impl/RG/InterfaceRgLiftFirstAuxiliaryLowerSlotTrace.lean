-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdSlots
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCarriedMasks
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRowIndices
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalReindex
import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySpinCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Lower retained slot slices tied to the actual copied interface -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- A copied outer owner has the same directional row slices of plane
lozenges, including on a winding collar. The copy identifies occupied
slots through the common lift and keeps their complete projected slices. -/
theorem auxiliaryLiftFirst_historyCopy_outerSlots_with_trace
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
    let t := A - B
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : ↥X.history.lower.outerDefects ≃ ↥Y.history.lower.outerDefects,
      ∀ d, ∃ (r : Square) (_ : r ∈ cylAxisSupportLift G 0 d.val.support),
        let F := cylLiftFirstComponentFaces G 0 (auxiliaryReference S) d.val.support r
        let F' := cylLiftFirstComponentFaces G' 0 (auxiliaryReference S')
          (e d).val.support (r + axisPlanePoint 0 t)
        r + axisPlanePoint 0 t ∈ cylAxisSupportLift G' 0 (e d).val.support ∧
          AuxiliaryLiftFirstSlotSlices G G' 0 F F' := by
  intro S' G' a b A B t W
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  obtain ⟨Y, _, _, hI, ⟨e, he⟩, _⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + t) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  have hψ := (auxiliaryReference_isMonotone S').1
  have ha := (auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M).1
  refine ⟨Y, hI, e, fun d => ?_⟩
  obtain ⟨r, hr, hf, hc⟩ := ha d
  refine ⟨r, hr, ?_⟩
  intro F F'
  obtain ⟨hz, hm⟩ := liftFirst_lowerComponentMask_at_root 0 he d r hr hf hc
  refine ⟨hz, ?_⟩
  have hm' : F' = orientedFaceShift t '' F := hm
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 :=
    fun h => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 h)
  let h := fun z => charge (axisDefectSupport.axisFiber 0 φ z)
  have hg : AxisHeightGraph 0 φ h := axisHeightGraph_of_antitone 0 φ (auxiliaryReference_isMonotone S).1
    (auxiliaryReference_hasFiberEnds S 0 hactive)
  apply liftFirst_slotSlices_of_shift G G' 0 F F' t ht hm'
  intro x hx y hy
  exact liftFirst_anchoredSlots_eq_iff P hP root S.planeMatching S'.planeMatching hM hN
    0 hg (auxiliaryReference_periodic S) (auxiliaryReference_periodic S') hψ t
    refCopy _ hf x y hx hy

/-- A copied inner owner has the same row slices on the actual physical
intermediate graph. Slice agreement is computed before filtering common
faces of the original reference, so a fold does not identify physical walls. -/
theorem auxiliaryLiftFirst_historyCopy_innerSlots_with_trace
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
    let t := A - B
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : ↥X.history.lower.innerDefects ≃ ↥Y.history.lower.innerDefects,
      ∀ d, ∃ (r : Square) (_ : r ∈ cylAxisSupportLift G 1 d.val.support),
        let F := cylLiftFirstComponentFaces G 1 X.history.lower.intermediate d.val.support r
        let F' := cylLiftFirstComponentFaces G' 1 Y.history.lower.intermediate
          (e d).val.support (r + axisPlanePoint 1 t)
        r + axisPlanePoint 1 t ∈ cylAxisSupportLift G' 1 (e d).val.support ∧
          AuxiliaryLiftFirstSlotSlices G G' 1 F F' ∧
          AuxiliaryLiftFirstSlotSlices G G' 1 (F ∩ orientedReferenceFaces (auxiliaryReference S))
            (F' ∩ orientedReferenceFaces (auxiliaryReference S')) := by
  intro S' G' a b A B t W
  let φ := auxiliaryReference S
  let ψ := auxiliaryReference S'
  let H := X.history.lower.intermediate
  obtain ⟨Y, hY, _, hI, _, ⟨e, he⟩⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  let H' := Y.history.lower.intermediate
  obtain ⟨T', _, _, _, _, _, _, _, _, hcopy, hT, _⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW S'.planeMatching hN height
  have heq : T' = H' :=
    auxiliaryStageCopy_eq_of_support S'.planeMatching W A B φ H T' H' hT hY
  rw [heq] at hcopy
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have copy (c : Cube) (hc : MeetsW W c) : H' (c + t) = H c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := (hcopy (c + A) hca).1
    change H' (c + A - B) = H (c + A - A) at hh
    rwa [add_sub_cancel_right, add_sub_assoc] at hh
  have refCopy (c : Cube) (hc : MeetsW W c) : ψ (c + t) = φ c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change φ (c + A - A) = ψ (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  have hanti := antitoneIn1_of_hmsosSurface Y.history.lower.intermediateHmsos
  have ha := (auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M).2
  refine ⟨Y, hI, e, fun d => ?_⟩
  obtain ⟨r, hr, hf, hc⟩ := ha d
  refine ⟨r, hr, ?_⟩
  intro F F'
  obtain ⟨hz, hm⟩ := liftFirst_lowerComponentMask_at_root 1 he d r hr hf hc
  refine ⟨hz, ?_⟩
  have hm' : F' = orientedFaceShift t '' F := hm
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 :=
    fun h => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 h)
  let h := fun z => charge (axisDefectSupport.axisFiber 1 H z)
  have hg : AxisHeightGraph 1 H h := axisHeightGraph_of_antitone 1 H
    (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos) (X.innerStep.2 hactive).2.1
  have hindex (x : OrientedReferenceFace) (hx : x ∈ F) (y : OrientedReferenceFace) (hy : y ∈ F) :
      cylLiftFirstFaceIndex G 1 (cylOrientedFace G x) =
        cylLiftFirstFaceIndex G 1 (cylOrientedFace G y) ↔
      cylLiftFirstFaceIndex G' 1 (cylOrientedFace G' (orientedFaceShift t x)) =
        cylLiftFirstFaceIndex G' 1 (cylOrientedFace G' (orientedFaceShift t y)) :=
    liftFirst_anchoredSlots_eq_iff P hP root S.planeMatching S'.planeMatching hM hN
      1 hg X.history.lower.intermediatePeriodic.1 Y.history.lower.intermediatePeriodic.1 hanti t
      copy _ hf x y hx hy
  refine ⟨liftFirst_slotSlices_of_shift G G' 1 F F' t ht hm' hindex, ?_⟩
  have hret : F' ∩ orientedReferenceFaces ψ =
      orientedFaceShift t '' (F ∩ orientedReferenceFaces φ) := by
    rw [hm']
    ext q
    constructor
    · rintro ⟨⟨f, hfF, rfl⟩, hψ⟩
      exact ⟨f, ⟨hfF, (liftFirst_orientedFace_mem_iff_of_copy φ ψ t refCopy f (hf f hfF)).mpr hψ⟩, rfl⟩
    · rintro ⟨f, ⟨hfF, hφ⟩, rfl⟩
      exact ⟨⟨f, hfF, rfl⟩, (liftFirst_orientedFace_mem_iff_of_copy φ ψ t refCopy f (hf f hfF)).mp hφ⟩
  exact liftFirst_slotSlices_of_shift G G' 1 _ _ t ht hret (fun x hx y hy => hindex x hx.1 y hy.1)

end TiltedIsing.Impl.RG
