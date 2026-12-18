-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The actual destination owner's third-stage support and wall mask -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- On a separated family, a lifted support component through a supported
root is the same in the single owner's support and in the patched stage. -/
theorem cylLiftFirstComponent_eq_patch {Λ : Type} [AddCommGroup Λ] {G : Λ →+ Cube}
    (i : Fin 3) {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (hF : CylAxisDefectFamilySeparated F) (d : ↥F) (r : Square)
    (hr : r ∈ cylAxisSupportLift G i d.val.support) :
    liftFirstSupportComponent (axisDefectSupport i (combineCylAxisDefectFamily G i τ F hF) τ) r =
      cylLiftedSupportComponent G i d.val.support r := by
  let E := axisDefectSupport i (combineCylAxisDefectFamily G i τ F hF) τ
  let K := cylAxisSupportLift G i d.val.support
  have hK : K ⊆ E := by
    intro z hz
    change z ∈ cylAxisSupportLift G i d.val.support at hz
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    change axisPlanePoint i c ∈ axisDefectSupport i (combineCylAxisDefectFamily G i τ F hF) τ
    rw [axisDefectSupport_eq_changedCube_image]
    exact ⟨c, cyl_patch_changed_spin_of_member F hF d.val d.property c hc, rfl⟩
  have step {x y : Square} (hx : x ∈ K) (hy : y ∈ E) (hxy : SqStarAdj x y) : y ∈ K := by
    change y ∈ axisDefectSupport i (combineCylAxisDefectFamily G i τ F hF) τ at hy
    rw [axisDefectSupport_eq_changedCube_image] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨e, he, hs⟩ := cyl_patch_changed_spin_support F hF c hc
    by_cases hd : d.val = e
    · change axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support
      rwa [hd]
    · exact (hF d.val d.property e he hd _ hx _ hs (Or.inr ⟨x, _, rfl, rfl, hxy⟩)).elim
  ext z
  constructor
  · intro hz
    have hpath : Relation.ReflTransGen
        (fun x y => x ∈ E ∧ y ∈ E ∧ SqStarAdj x y) r z := hz.2
    have lift : ∀ {w}, Relation.ReflTransGen
        (fun x y => x ∈ E ∧ y ∈ E ∧ SqStarAdj x y) r w →
        w ∈ K ∧ Relation.ReflTransGen (fun x y => x ∈ K ∧ y ∈ K ∧ SqStarAdj x y) r w := by
      intro w hw
      induction hw with
      | refl => exact ⟨hr, .refl⟩
      | tail _ h ih =>
        have hy := step ih.1 h.2.1 h.2.2
        exact ⟨hy, ih.2.tail ⟨ih.1, hy, h.2.2⟩⟩
    exact lift hpath
  · intro hz
    refine ⟨hK hz.1, ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hK h.1, hK h.2.1, h.2.2⟩) r z hz.2

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The assembled destination history, with its actual third-stage defect
owners, has the translated one-component reference masks. The statement
selects each complete stack on the reconstructed lower output. -/
theorem auxiliaryLiftFirst_historyCopy_thirdOwnerMasks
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
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects,
        ∀ (d : ↥X.history.verticalDefects) (r : Square),
          r ∈ cylAxisSupportLift G 2 d.val.support →
          AuxiliaryLiftFirstThirdAnchored X W d r →
          ∀ p : L, let u := A - B + auxiliaryPeriodMap S' p
            let z := r + axisPlanePoint 2 u
            cylLiftedSupportComponent (auxiliaryPeriodMap S') 2 (e d).val.support z =
              auxiliaryLiftFirstThirdSupportPiece X S'.planeMatching (A - B) d r p ∧
            cylLiftFirstComponentFaces (auxiliaryPeriodMap S') 2 Y.history.lower.finalSurface (e d).val.support z =
              orientedFaceShift u '' cylLiftFirstComponentFaces G 2 X.history.lower.finalSurface d.val.support r := by
  intro S' a b A B W
  let N' := S'.planeMatching
  obtain ⟨Y, hcopy, _, hYH, hYI, _, _, e, he⟩ :=
    auxiliaryLiftFirst_historyCopy_with_owners X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Z, _, _, hZH, hZI, _, hchange⟩ :=
    auxiliaryLiftFirst_historyCopy X P hP root hM hW N hN h₃M h₃N height
  let H := X.history.lower.finalSurface
  let I := X.history.interface
  let H' := Y.history.lower.finalSurface
  let I' := Y.history.interface
  let t := A - B
  have hH := auxiliaryStageCopy_eq_of_support N' W A B (auxiliaryReference S) H
    Z.history.lower.finalSurface H' hZH hYH
  have hI := auxiliaryStageCopy_eq_of_support N' W A B (auxiliaryReference S) I
    Z.history.interface I' hZI hYI
  rw [hH, hI] at hchange
  refine ⟨Y, hYH, hYI, e, ?_⟩
  intro d r hr hd p u z
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have copy (c : Cube) (hc : MeetsW W c) : H' (c + t) = H c := by
    have hc' : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := (hcopy (c + A) hc').2.1
    change H' (c + A - B) = H (c + A - A) at hh
    rwa [add_sub_cancel_right, add_sub_assoc] at hh
  have howner : z ∈ cylAxisSupportLift (auxiliaryPeriodMap S') 2 (e d).val.support := by
    have hr' := hr
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hr'
    obtain ⟨c, hc, hcr⟩ := hr'
    have hc' : I c ≠ H c := by
      change X.history.interface c ≠ X.history.lower.finalSurface c
      rw [X.history.interfaceIsPatch]
      exact cyl_patch_changed_spin_of_member X.history.verticalDefects
        X.history.verticalSeparated d.val d.property c hc
    have hcW := hd.2 c (hcr.symm ▸ (show r ∈ cylLiftedSupportComponent G 2 d.val.support r from ⟨hr, .refl⟩)) hc'
    have hca : IsWCube W (c + A) := fun j => by rw [hexTri_vertical _ _ hA]; exact hcW j
    have hcc : I (c + A - A) ≠ H (c + A - A) := by rwa [add_sub_cancel_right]
    have hed := (he d (c + A) hca hcc).mp (by
      rw [add_sub_cancel_right]
      change axisPlanePoint 2 c ∈ cylAxisSupportLift G 2 d.val.support
      rwa [hcr])
    change (QuotientAddGroup.mk z : CylAxisSquareTorus (auxiliaryPeriodMap S') 2) ∈ (e d).val.support
    have hx : z = axisProjection 2 (c + A - B + auxiliaryPeriodMap S' p) := by
      change r + axisProjection 2 u = _
      have hcr' : axisProjection 2 c = r := hcr
      rw [← hcr', ← map_add]
      congr 1
      dsimp [u]
      abel
    rw [hx]
    have hq : (QuotientAddGroup.mk (axisProjection 2 (c + A - B + auxiliaryPeriodMap S' p)) :
        CylAxisSquareTorus (auxiliaryPeriodMap S') 2) =
        QuotientAddGroup.mk (axisProjection 2 (c + A - B)) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr ⟨p, by rw [map_add, add_sub_cancel_left]; rfl⟩
    rwa [hq]
  have hK := auxiliaryLiftFirst_thirdCopy_component X P hP root hM hW N' hN
    a b H' I' Y.history.lower.finalSos Y.history.lower.finalPeriodic.1 copy hchange d r hr hd p
  have hpatch := cylLiftFirstComponent_eq_patch 2 Y.history.verticalDefects
    Y.history.verticalSeparated (e d) z howner
  rw [← Y.history.interfaceIsPatch] at hpatch
  have hpart : cylLiftedSupportComponent (auxiliaryPeriodMap S') 2 (e d).val.support z =
      auxiliaryLiftFirstThirdSupportPiece X N' t d r p := hpatch.symm.trans hK
  refine ⟨hpart, ?_⟩
  exact (congrArg (fun K : Set Square => axisReferenceFootprint 2 H' (nbhd2 K)) hpart).trans
    (auxiliaryLiftFirst_thirdCopy_shiftedWallMask X P root H' Y.history.lower.finalSos u
    (fun c hc => by
      change H' (c + (t + matchingPeriodHom N' p)) = H c
      rw [← add_assoc]
      exact (Y.history.lower.finalPeriodic.1 p (c + t)).trans (copy c hc))
    d r hd.1).symm

end TiltedIsing.Impl.RG
