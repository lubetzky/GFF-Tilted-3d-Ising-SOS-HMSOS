-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCarrierReadout
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerChanges
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Transport of the carried lower masks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- A copied lower collar has its translated supported root and complete mask. -/
theorem liftFirst_lowerComponentMask_at_root {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} (i : Fin 3) {ρ ρ' σ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    {W : Set HexVertex} {t : Cube} {e : ↥F ≃ ↥F'}
    (hm : AuxiliaryLiftFirstOwnerMasks i σ W t e)
    (d : ↥F) (r : Square) (hr : r ∈ cylAxisSupportLift G i d.val.support)
    (hf : ∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W)
    (hc : ∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
      σ c ≠ ρ c → IsWCube W c) :
    r + axisPlanePoint i t ∈ cylAxisSupportLift G' i (e d).val.support ∧
      cylLiftFirstComponentFaces G' i ρ' (e d).val.support (r + axisPlanePoint i t) =
        orientedFaceShift t '' cylLiftFirstComponentFaces G i ρ d.val.support r := by
  obtain ⟨hK, hface⟩ := hm d r hr hf hc 0
  rw [map_zero, add_zero] at hK hface
  have hz : r + axisPlanePoint i t ∈ cylLiftedSupportComponent G' i (e d).val.support
      (r + axisPlanePoint i t) := by
    rw [hK]
    change r + axisPlanePoint i t - axisPlanePoint i t ∈ cylLiftedSupportComponent G i d.val.support r
    rw [add_sub_cancel_right]
    exact ⟨hr, .refl⟩
  exact ⟨hz.1, hface⟩

private theorem lowerChangedRepresentative {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} (i : Fin 3) {ρ ρ' σ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    (hF : CylAxisDefectFamilySeparated F) (hσ : σ = combineCylAxisDefectFamily G i ρ F hF)
    {W : Set HexVertex} {t : Cube} {e : ↥F ≃ ↥F'}
    (hm : AuxiliaryLiftFirstOwnerMasks i σ W t e)
    (d : ↥F) (r : Square) (hr : r ∈ cylAxisSupportLift G i d.val.support)
    (hf : ∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W)
    (hc : ∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
      σ c ≠ ρ c → IsWCube W c) :
    ∃ c, IsWCube W c ∧ d.val.configuration c ≠ ρ c ∧
      axisPlanePoint i (c + t) ∈ cylAxisSupportLift G' i (e d).val.support := by
  have hs := hr
  rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hs
  obtain ⟨c, hcd, hcr⟩ := hs
  have hchange : σ c ≠ ρ c := by
    rw [hσ]
    exact cyl_patch_changed_spin_of_member F hF d.val d.property c hcd
  refine ⟨c, hc c (hcr.symm ▸ (show r ∈ cylLiftedSupportComponent G i d.val.support r
    from ⟨hr, .refl⟩)) hchange, hcd, ?_⟩
  have h := (liftFirst_lowerComponentMask_at_root i hm d r hr hf hc).1
  change axisProjection i c = r at hcr
  change axisProjection i (c + t) ∈ _
  rwa [map_add, hcr]

/-- Each assigned lower mask is saturated under physical periods. -/
theorem liftFirst_assignedFootprint_shift_mem {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {ρ : Cube → Bool} {hρ : IsMonotoneSurface ρ} (H : CylTwoStepHistory G ρ hρ)
    (hper : CylPeriodic G ρ) (p : L) (d : CylHistoryDefect H)
    (f : OrientedReferenceFace) (hf : f ∈ cylLiftFirstHistoryAssignedFootprint H d) :
    orientedFaceShift (G p) f ∈ cylLiftFirstHistoryAssignedFootprint H d := by
  rcases d with d | d
  · exact (cylLiftFirstFaces_translate G 0 ρ hper d.val.support p f).mpr hf
  · obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp
      (show f ∈ cylLiftFirstHistoryCarriedFootprint H d from hf)
    refine Set.mem_iUnion₂.mpr ⟨orientedFaceShift (G p) q,
      (cylLiftFirstFaces_translate G 1 H.intermediate H.intermediatePeriodic.1 d.val.support p q).mpr hq, ?_⟩
    rcases hr with ⟨rfl, hqI, hqρ⟩ | ⟨a, ha, hf⟩
    · exact Or.inl ⟨rfl, orientedFace_shift_mem H.intermediatePeriodic.1 p f hqI,
        orientedFace_shift_mem hper p f hqρ⟩
    · refine Or.inr ⟨a, ⟨orientedFace_shift_mem a.val.periodicBubbleFree.1 p q ha.1, ?_⟩,
        (cylLiftFirstFaces_translate G 0 ρ hper a.val.support p f).mpr hf⟩
      intro h
      have hh := orientedFace_shift_mem hper (-p) (orientedFaceShift (G p) q) h
      apply ha.2
      rcases q with ⟨⟨c, j⟩, b⟩
      simpa [orientedFaceShift, interfaceTranslateBond] using hh

private theorem assignedFootprints_inter_nonempty_iff {L : Type} [AddCommGroup L]
    {G : L →+ Cube} {ρ : Cube → Bool} {hρ : IsMonotoneSurface ρ}
    (H : CylTwoStepHistory G ρ hρ) (hper : CylPeriodic G ρ) (d e : CylHistoryDefect H) :
    (cylLiftFirstHistoryAssignedFootprint H d ∩ cylLiftFirstHistoryAssignedFootprint H e).Nonempty ↔
      ((cylOrientedFace G '' cylLiftFirstHistoryAssignedFootprint H d) ∩
        (cylOrientedFace G '' cylLiftFirstHistoryAssignedFootprint H e)).Nonempty := by
  constructor
  · rintro ⟨q, hd, he⟩
    exact ⟨_, ⟨q, hd, rfl⟩, ⟨q, he, rfl⟩⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, g, hg, he⟩
    obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G g f).mp he
    exact ⟨_, liftFirst_assignedFootprint_shift_mem H hper p d f hf, hg⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The copied inner masks with their actual outer creators yield the same
carried lower overlap graph on two matchings containing the anchored window. -/
theorem auxiliaryLiftFirst_historyCopy_carriedMasks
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
    let H := X.history.lower
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ (e₀ : CylHistoryOuterDefect H ≃ CylHistoryOuterDefect Y.history.lower)
        (e₁ : CylHistoryInnerDefect H ≃ CylHistoryInnerDefect Y.history.lower),
        (∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' cylLiftFirstHistoryAssignedFootprint H d)
          (cylOrientedFace G' '' cylLiftFirstHistoryAssignedFootprint Y.history.lower
            (Equiv.sumCongr e₀ e₁ d))) ∧
        AuxiliaryLiftFirstChangedOwnerCopy W t e₀ ∧
        AuxiliaryLiftFirstChangedOwnerCopy W t e₁ ∧
        ∃ iso : cylLiftFirstHistoryOverlapGraph H ≃g cylLiftFirstHistoryOverlapGraph Y.history.lower,
          ∀ d, iso d = Equiv.sumCongr e₀ e₁ d := by
  intro S' G' a b A B t W H
  obtain ⟨Y, hH, hJ, hI, hface, e₀, hs₀, hcreator⟩ :=
    auxiliaryLiftFirst_historyCopy_outerCreators X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Z, _, _, hIZ, ⟨e₀', hm₀⟩, ⟨e₁, hm₁⟩⟩ :=
    auxiliaryLiftFirst_historyCopy_lowerOwnerMasks X P hP root hM hW N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  let H' := Y.history.lower
  let R := auxiliaryReference S
  let R' := auxiliaryReference S'
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  obtain ⟨roots₀, roots₁⟩ := auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift X P hP root hW h₃M
  choose r₀ hr₀ hf₀ hc₀ using roots₀
  have heq : e₀ = e₀' := by
    ext d
    have hs := hr₀ d
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hs
    obtain ⟨c, hc, hcr⟩ := hs
    have hd : H.intermediate c ≠ R c := by
      rw [H.intermediateIsPatch]
      exact cyl_patch_changed_spin_of_member H.outerDefects H.outerSeparated d.val d.property c hc
    have hw := hc₀ d c (hcr.symm ▸ (show r₀ d ∈ cylLiftedSupportComponent
      G 0 d.val.support (r₀ d) from ⟨hr₀ d, .refl⟩)) hd
    have hwA : IsWCube W (c + A) := fun j => by rw [hexTri_vertical _ _ hA]; exact hw j
    have hq := hs₀ d (c + A) hwA (by rwa [add_sub_cancel_right])
    rw [add_sub_cancel_right, add_sub_assoc] at hq
    have ha := hq.mp (show axisPlanePoint 0 c ∈ cylAxisSupportLift G 0 d.val.support from hcr ▸ hr₀ d)
    have hb := (liftFirst_lowerComponentMask_at_root 0 hm₀ d (r₀ d) (hr₀ d) (hf₀ d) (hc₀ d)).1
    change axisProjection 0 c = r₀ d at hcr
    have hp : r₀ d + axisPlanePoint 0 t = axisProjection 0 (c + t) := by
      rw [← hcr, map_add]
      rfl
    rw [hp] at hb
    by_contra hne
    exact H'.outerSeparated _ (e₀ d).property _ (e₀' d).property hne _ ha _ hb (Or.inl rfl)
  subst e₀'
  obtain ⟨Z, _, _, hIZ, ⟨E₀, hE₀⟩, ⟨E₁, hE₁⟩, _⟩ :=
    auxiliaryLiftFirst_historyCopy_ownerChanges X P hP root hM hW N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  have change₀ : AuxiliaryLiftFirstChangedOwnerCopy W t e₀ :=
    liftFirst_changedOwnerCopy_of_representatives H'.outerSeparated e₀ hE₀
      (fun d => lowerChangedRepresentative 0 H.outerSeparated H.intermediateIsPatch hm₀
        d (r₀ d) (hr₀ d) (hf₀ d) (hc₀ d))
  have change₁ : AuxiliaryLiftFirstChangedOwnerCopy W t e₁ := by
    apply liftFirst_changedOwnerCopy_of_representatives H'.innerSeparated e₁ hE₁
    intro d
    obtain ⟨r, hr, hf, hc⟩ := roots₁ d
    exact lowerChangedRepresentative 1 H.innerSeparated H.finalIsPatch hm₁ d r hr hf hc
  let D (d : CylHistoryOuterDefect H) := cylLiftFirstComponentFaces G 0 R d.val.support (r₀ d)
  let D' (d : CylHistoryOuterDefect H') :=
    cylLiftFirstComponentFaces G' 0 R' d.val.support (r₀ (e₀.symm d) + axisPlanePoint 0 t)
  have Dread (d : CylHistoryOuterDefect H) :
      cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint H d = cylOrientedFace G '' D d :=
    cylLiftFirstFaces_image_eq G 0 R (auxiliaryReference_periodic S) d.val.connected (hr₀ d)
  have Dcopy (d : CylHistoryOuterDefect H) : D' (e₀ d) = orientedFaceShift t '' D d := by
    change cylLiftFirstComponentFaces G' 0 R' (e₀ d).val.support
      (r₀ (e₀.symm (e₀ d)) + axisPlanePoint 0 t) = _
    rw [Equiv.symm_apply_apply]
    exact (liftFirst_lowerComponentMask_at_root 0 hm₀ d (r₀ d) (hr₀ d) (hf₀ d) (hc₀ d)).2
  have Dread' (d : CylHistoryOuterDefect H') :
      cylOrientedFace G' '' cylLiftFirstHistoryOuterFootprint H' d = cylOrientedFace G' '' D' d := by
    obtain ⟨d, rfl⟩ := e₀.surjective d
    apply cylLiftFirstFaces_image_eq G' 0 R' (auxiliaryReference_periodic S') (e₀ d).val.connected
    rw [Equiv.symm_apply_apply]
    exact (liftFirst_lowerComponentMask_at_root 0 hm₀ d (r₀ d) (hr₀ d) (hf₀ d) (hc₀ d)).1
  have masks (d : CylHistoryDefect H) : AuxiliaryLiftFirstRootedFaceCopy G G' W t
      (cylOrientedFace G '' cylLiftFirstHistoryAssignedFootprint H d)
      (cylOrientedFace G' '' cylLiftFirstHistoryAssignedFootprint H' (Equiv.sumCongr e₀ e₁ d)) := by
    rcases d with d | g
    · exact ⟨D d, hf₀ d, Dread d, (Dread' (e₀ d)).trans (congrArg _ (Dcopy d))⟩
    obtain ⟨r, hr, hf, hc⟩ := roots₁ g
    obtain ⟨hr', hmask⟩ := liftFirst_lowerComponentMask_at_root 1 hm₁ g r hr hf hc
    let F := cylLiftFirstComponentFaces G 1 H.intermediate g.val.support r
    let F' := orientedFaceShift t '' F
    let K := (F ∩ orientedReferenceFaces H.intermediate ∩ orientedReferenceFaces R) ∪
      ⋃ d, ⋃ (_ : ∃ f ∈ F, f ∈ cylAxisDefectAddedFaces d.val), D d
    let K' := (F' ∩ orientedReferenceFaces H'.intermediate ∩ orientedReferenceFaces R') ∪
      ⋃ d, ⋃ (_ : ∃ f ∈ F', f ∈ cylAxisDefectAddedFaces d.val), D' d
    have Fread := cylLiftFirstFaces_image_eq G 1 H.intermediate H.intermediatePeriodic.1 g.val.connected hr
    have Fread' := (cylLiftFirstFaces_image_eq G' 1 H'.intermediate H'.intermediatePeriodic.1
      (e₁ g).val.connected hr').trans (congrArg (fun E => cylOrientedFace G' '' E) hmask)
    have Kcopy : K' = orientedFaceShift t '' K := by
      ext q
      constructor
      · rintro (⟨⟨⟨f, hfF, rfl⟩, hi⟩, hR⟩ | hq)
        · have h := hface f (hf f hfF)
          exact ⟨f, Or.inl ⟨⟨hfF, h.1.mpr hi⟩, h.2.mpr hR⟩, rfl⟩
        · obtain ⟨d', ⟨_, ⟨f, hfF, rfl⟩, hfd⟩, hqd⟩ := Set.mem_iUnion₂.mp hq
          obtain ⟨d, rfl⟩ := e₀.surjective d'
          rw [Dcopy] at hqd
          obtain ⟨u, hu, rfl⟩ := hqd
          exact ⟨u, Or.inr (Set.mem_iUnion₂.mpr
            ⟨d, ⟨f, hfF, (hcreator d f (hf f hfF)).mpr hfd⟩, hu⟩), rfl⟩
      · rintro ⟨q, (hq | hq), rfl⟩
        · obtain ⟨⟨hfF, hi⟩, hR⟩ := hq
          have h := hface q (hf q hfF)
          exact Or.inl ⟨⟨⟨q, hfF, rfl⟩, h.1.mp hi⟩, h.2.mp hR⟩
        · obtain ⟨d, ⟨f, hfF, hfd⟩, hqd⟩ := Set.mem_iUnion₂.mp hq
          exact Or.inr (Set.mem_iUnion₂.mpr
            ⟨e₀ d, ⟨_, ⟨f, hfF, rfl⟩, (hcreator d f (hf f hfF)).mp hfd⟩,
              (Dcopy d).symm ▸ ⟨q, hqd, rfl⟩⟩)
    refine ⟨K, ?_, liftFirst_carriedFootprint_readout H (auxiliaryReference_periodic S)
      g F D Fread Dread, (liftFirst_carriedFootprint_readout H' (auxiliaryReference_periodic S')
        (e₁ g) F' D' Fread' Dread').trans (congrArg _ Kcopy)⟩
    rintro f (⟨⟨hfF, _⟩, _⟩ | hfD)
    · exact hf f hfF
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hfD
      exact hf₀ d f hd
  refine ⟨Y, hH, hJ, hI, e₀, e₁, masks, change₀, change₁, ⟨Equiv.sumCongr e₀ e₁, ?_⟩, fun _ => rfl⟩
  intro d d'
  have h := liftFirst_rootedFaceCopy_inter_nonempty_iff P hP root S.planeMatching S'.planeMatching
    hM hN t (masks d) (masks d')
  have hOverlap := (assignedFootprints_inter_nonempty_iff H (auxiliaryReference_periodic S) d d').trans
    (h.trans (assignedFootprints_inter_nonempty_iff H' (auxiliaryReference_periodic S')
      (Equiv.sumCongr e₀ e₁ d) (Equiv.sumCongr e₀ e₁ d')).symm)
  exact and_congr ((Equiv.sumCongr e₀ e₁).injective.ne_iff) hOverlap.symm

end TiltedIsing.Impl.RG
