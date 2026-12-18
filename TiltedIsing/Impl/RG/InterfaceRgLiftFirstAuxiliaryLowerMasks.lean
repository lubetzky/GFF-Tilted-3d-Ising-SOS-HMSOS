-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdOwnerMask
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerRecovery
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement

/-! # Lift-first masks of the assembled lower history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- On each period sheet of the destination, the owner has the translated
source support component and the corresponding mask on the actual reference. -/
def AuxiliaryLiftFirstOwnerMasks {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {ρ ρ' : Cube → Bool} (σ : Cube → Bool)
    {F : Finset (CylAxisDefect G i ρ)}
    {F' : Finset (CylAxisDefect G' i ρ')}
    (W : Set HexVertex) (t : Cube) (e : ↥F ≃ ↥F') : Prop :=
  ∀ (d : ↥F) (r : Square),
    r ∈ cylAxisSupportLift G i d.val.support →
    (∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
    (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
      σ c ≠ ρ c → IsWCube W c) →
    ∀ p : L,
      let u := t + G' p
      let z := r + axisPlanePoint i u
      cylLiftedSupportComponent G' i (e d).val.support z =
        {x | x - axisPlanePoint i u ∈ cylLiftedSupportComponent G i d.val.support r} ∧
      cylLiftFirstComponentFaces G' i ρ' (e d).val.support z =
        orientedFaceShift u '' cylLiftFirstComponentFaces G i ρ d.val.support r

private theorem ownerMasks_of_stageGeometry {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {ρ ρ' σ σ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)}
    {F' : Finset (CylAxisDefect G' i ρ')}
    (hF : CylAxisDefectFamilySeparated F) (hF' : CylAxisDefectFamilySeparated F')
    (hσ : σ = combineCylAxisDefectFamily G i ρ F hF)
    (hσ' : σ' = combineCylAxisDefectFamily G' i ρ' F' hF')
    {W : Set HexVertex} {A B : Cube} (hA : diagProj A = 0)
    (hgeom : ∀ (d : ↥F) (r : Square),
      r ∈ cylAxisSupportLift G i d.val.support →
      (∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
      (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
        σ c ≠ ρ c → IsWCube W c) →
      ∀ p : L,
        let u := A - B + G' p
        let z := r + axisPlanePoint i u
        let K := liftFirstSupportComponent (axisDefectSupport i σ' ρ') z
        K = {x | x - axisPlanePoint i u ∈
          cylLiftedSupportComponent G i d.val.support r} ∧
        axisReferenceFootprint i ρ' (nbhd2 K) =
          orientedFaceShift u '' cylLiftFirstComponentFaces G i ρ d.val.support r)
    (hm : AuxiliaryOwnerSupportMatch i F F' σ W A B) :
    ∃ e : ↥F ≃ ↥F', AuxiliaryLiftFirstOwnerMasks i σ W (A - B) e := by
  obtain ⟨e, he⟩ := hm
  refine ⟨e, ?_⟩
  intro d r hr hfaces hchanged p u z
  have hz : z ∈ cylAxisSupportLift G' i (e d).val.support := by
    have hs := hr
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hs
    obtain ⟨c, hc, hcr⟩ := hs
    have hd : σ c ≠ ρ c := by
      rw [hσ]
      exact cyl_patch_changed_spin_of_member F hF d.val d.property c hc
    have hw := hchanged c (hcr.symm ▸ (show r ∈ cylLiftedSupportComponent
      G i d.val.support r from ⟨hr, .refl⟩)) hd
    have hwA : IsWCube W (c + A) := fun j => by
      rw [hexTri_vertical _ _ hA]
      exact hw j
    have hq := (he d (c + A) hwA (by rwa [add_sub_cancel_right])).mp (by
      rw [add_sub_cancel_right]
      change axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support
      rwa [hcr])
    change (QuotientAddGroup.mk z : CylAxisSquareTorus G' i) ∈ (e d).val.support
    have hqz : (QuotientAddGroup.mk z : CylAxisSquareTorus G' i) =
        QuotientAddGroup.mk (axisProjection i (c + A - B)) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      refine ⟨p, ?_⟩
      change axisProjection i (G' p) = z - axisProjection i (c + A - B)
      change axisProjection i c = r at hcr
      dsimp [z, u]
      rw [← hcr]
      change axisProjection i (G' p) = axisProjection i c +
        axisProjection i (A - B + G' p) - axisProjection i (c + A - B)
      simp only [map_add, map_sub]
      abel
    rwa [hqz]
  have hpatch := cylLiftFirstComponent_eq_patch i F' hF' (e d) z hz
  rw [← hσ'] at hpatch
  obtain ⟨hK, hmask⟩ := hgeom d r hr hfaces hchanged p
  exact ⟨hpatch.symm.trans hK, by
    change axisReferenceFootprint i ρ' (nbhd2 (cylLiftedSupportComponent
      G' i (e d).val.support z)) = _
    rwa [← hpatch]⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂

/-- The actual two lower families of one assembled copied history have the
sheetwise lift-first masks. The inner mask is on the copied physical
intermediate surface (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_lowerOwnerMasks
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
    let R := auxiliaryReference S
    let H := X.history.lower.intermediate
    let J := X.history.lower.finalSurface
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B R H Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B R J Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B R X.history.interface Y.history.interface ∧
      (∃ e₀ : ↥X.history.lower.outerDefects ≃ ↥Y.history.lower.outerDefects,
        AuxiliaryLiftFirstOwnerMasks 0 H W (A - B) e₀) ∧
      (∃ e₁ : ↥X.history.lower.innerDefects ≃ ↥Y.history.lower.innerDefects,
        AuxiliaryLiftFirstOwnerMasks 1 J W (A - B) e₁) := by
  intro S' a b A B W R H J
  obtain ⟨Y, _, hYH, hYJ, hYI, hm₀, hm₁, _⟩ :=
    auxiliaryLiftFirst_historyCopy_with_owners X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨H', J', hH', hJ', hg₀, hg₁⟩ :=
    auxiliaryLiftFirst_lowerStageCopy_geometry_with_support X P hP root hM hW h₃M
      S'.planeMatching hN height
  have heH := auxiliaryStageCopy_eq_of_support S'.planeMatching W A B R H
    H' Y.history.lower.intermediate hH' hYH
  have heJ := auxiliaryStageCopy_eq_of_support S'.planeMatching W A B R J
    J' Y.history.lower.finalSurface hJ' hYJ
  rw [heH] at hg₀ hg₁
  rw [heJ] at hg₁
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  refine ⟨Y, hYH, hYJ, hYI, ?_, ?_⟩
  · by_cases h₀ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0
    · obtain ⟨e, _⟩ := hm₀
      exact ⟨e, fun d => (Finset.ne_empty_of_mem d.property
        ((auxiliaryHistory_inactiveDefects X).1 h₀)).elim⟩
    · refine ownerMasks_of_stageGeometry 0 X.history.lower.outerSeparated Y.history.lower.outerSeparated
        X.history.lower.intermediateIsPatch Y.history.lower.intermediateIsPatch hA ?_ hm₀
      intro d r hr hf hc p
      exact (hg₀ h₀).2 d r hr ⟨hf, hc⟩ p
  · by_cases h₁ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0
    · obtain ⟨e, _⟩ := hm₁
      exact ⟨e, fun d => (Finset.ne_empty_of_mem d.property
        ((auxiliaryHistory_inactiveDefects X).2 h₁)).elim⟩
    · refine ownerMasks_of_stageGeometry 1 X.history.lower.innerSeparated Y.history.lower.innerSeparated
        X.history.lower.finalIsPatch Y.history.lower.finalIsPatch hA ?_ hm₁
      intro d r hr hf hc p
      exact (hg₁ h₁).2 d r hr ⟨hf, hc⟩ p

end TiltedIsing.Impl.RG
