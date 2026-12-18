-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Outer creators on the common lifted window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem addedFace_iff_patch_and_endpoint {L : Type} [AddCommGroup L]
    {G : L →+ Cube} {i : Fin 3} {ρ σ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} (hF : CylAxisDefectFamilySeparated F)
    (hσ : σ = combineCylAxisDefectFamily G i ρ F hF) (d : ↥F) (f : OrientedReferenceFace) :
    f ∈ cylAxisDefectAddedFaces d.val ↔
      f ∈ orientedReferenceFaces σ ∧ f ∉ orientedReferenceFaces ρ ∧
      ((σ f.1.1 ≠ ρ f.1.1 ∧ axisPlanePoint i f.1.1 ∈ cylAxisSupportLift G i d.val.support) ∨
       (σ (f.1.1 + TiltedIsing.unitVec f.1.2) ≠ ρ (f.1.1 + TiltedIsing.unitVec f.1.2) ∧
        axisPlanePoint i (f.1.1 + TiltedIsing.unitVec f.1.2) ∈ cylAxisSupportLift G i d.val.support)) := by
  have face := combineCylAxisDefectFamily_face_congr F hF d.val d.property f
  rw [← hσ] at face
  have changed (c : Cube) (hc : d.val.configuration c ≠ ρ c) :
      σ c ≠ ρ c ∧ axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support := by
    refine ⟨?_, d.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hc⟩
    rw [hσ]
    exact cyl_patch_changed_spin_of_member F hF d.val d.property c hc
  constructor
  · intro hf
    refine ⟨(face (cylAxisDefect_changedFace_incident d.val f (Or.inl hf))).mpr hf.1, hf.2, ?_⟩
    by_cases h : d.val.configuration f.1.1 = ρ f.1.1
    · right
      apply changed
      intro h'
      exact hf.2 ((orientedReferenceFaces_mem_congr d.val.configuration ρ f h h').mp hf.1)
    · exact Or.inl (changed _ h)
  · rintro ⟨hf, hρ, he | he⟩
    · exact ⟨(face (Or.inl he.2)).mp hf, hρ⟩
    · exact ⟨(face (Or.inr he.2)).mp hf, hρ⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The outer-owner equivalence from the actual history copy preserves the creator of
each anchored new intermediate face (§3.2 [`sec:sos`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_outerCreators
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
        X.history.lower.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      (∀ f : OrientedReferenceFace, (∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
        (f ∈ orientedReferenceFaces X.history.lower.intermediate ↔
          orientedFaceShift (A - B) f ∈ orientedReferenceFaces Y.history.lower.intermediate) ∧
        (f ∈ orientedReferenceFaces (auxiliaryReference S) ↔
          orientedFaceShift (A - B) f ∈ orientedReferenceFaces (auxiliaryReference S'))) ∧
      ∃ e : ↥X.history.lower.outerDefects ≃ ↥Y.history.lower.outerDefects,
        (∀ d c, IsWCube W c →
          X.history.lower.intermediate (c - A) ≠ auxiliaryReference S (c - A) →
          ((QuotientAddGroup.mk (axisProjection 0 (c - A)) : CylAxisSquareTorus G 0)
              ∈ d.val.support ↔
            (QuotientAddGroup.mk (axisProjection 0 (c - B)) :
              CylAxisSquareTorus (auxiliaryPeriodMap S') 0) ∈ (e d).val.support)) ∧
        (∀ d f, (∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
          (f ∈ cylAxisDefectAddedFaces d.val ↔
            orientedFaceShift (A - B) f ∈ cylAxisDefectAddedFaces (e d).val)) := by
  intro S' a b A B W
  let t := A - B
  let H := X.history.lower
  let R := auxiliaryReference S
  let R' := auxiliaryReference S'
  obtain ⟨Y, hcopy, hH, hJ, hI, ⟨e, he⟩, _, _⟩ :=
    auxiliaryLiftFirst_historyCopy_with_owners X P hP root hM hW N hN h₃M h₃N height
  let H' := Y.history.lower
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have meets (c : Cube) (hc : MeetsW W c) : MeetsW W (c + A) := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
  have copy (c : Cube) (hc : MeetsW W c) : H'.intermediate (c + t) = H.intermediate c := by
    have hh := (hcopy (c + A) (meets c hc)).1
    rwa [add_sub_cancel_right, add_sub_assoc] at hh
  have refCopy (c : Cube) (hc : MeetsW W c) : R' (c + t) = R c := by
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) (meets c hc)
    change R (c + A - A) = R' (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  refine ⟨Y, hH, hJ, hI, fun f hf =>
    ⟨liftFirst_orientedFace_mem_iff_of_copy H.intermediate H'.intermediate t copy f hf,
      liftFirst_orientedFace_mem_iff_of_copy R R' t refCopy f hf⟩, e, he, ?_⟩
  intro d f hf
  change f ∈ cylAxisDefectAddedFaces d.val ↔
    orientedFaceShift t f ∈ cylAxisDefectAddedFaces (e d).val
  refine (addedFace_iff_patch_and_endpoint H.outerSeparated H.intermediateIsPatch d f).trans
    (Iff.trans ?_ (addedFace_iff_patch_and_endpoint H'.outerSeparated H'.intermediateIsPatch
      (e d) (orientedFaceShift t f)).symm)
  rw [← liftFirst_orientedFace_mem_iff_of_copy H.intermediate H'.intermediate t copy f hf,
    ← liftFirst_orientedFace_mem_iff_of_copy R R' t refCopy f hf]
  have endpoint (c : Cube) (hc : MeetsW W c) :
      (H.intermediate c ≠ R c ∧ axisPlanePoint 0 c ∈ cylAxisSupportLift G 0 d.val.support) ↔
      (H'.intermediate (c + t) ≠ R' (c + t) ∧ axisPlanePoint 0 (c + t) ∈
        cylAxisSupportLift (auxiliaryPeriodMap S') 0 (e d).val.support) := by
    rw [copy c hc, refCopy c hc]
    apply and_congr_right
    intro hd
    have hall : IsWCube W c := by
      obtain ⟨j, hj⟩ := hc
      apply hexTri_all_mem_of_one (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj)
        c (fun k => hW (auxiliaryLiftFirst_stageChange_in_window X _ (Or.inl rfl) c hd
          (hexTri_mem_projection c k))) hj
    have hca : IsWCube W (c + A) := fun k => by rw [hexTri_vertical _ _ hA]; exact hall k
    have hh := he d (c + A) hca (by rwa [add_sub_cancel_right])
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh
  let v := (plaquetteEdge f.1.1 f.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles f.1 :=
    (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
  obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
  obtain ⟨k, hk⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
  have h₁ := endpoint f.1.1 ⟨j, hj ▸ hf v hv⟩
  have h₂ := endpoint (f.1.1 + TiltedIsing.unitVec f.1.2) ⟨k, hk ▸ hf v hv⟩
  have hs : f.1.1 + TiltedIsing.unitVec f.1.2 + t =
      f.1.1 + t + TiltedIsing.unitVec f.1.2 := add_right_comm _ _ _
  rw [hs] at h₂
  exact and_congr_right (fun _ => and_congr_right (fun _ => or_congr h₁ h₂))

end TiltedIsing.Impl.RG
