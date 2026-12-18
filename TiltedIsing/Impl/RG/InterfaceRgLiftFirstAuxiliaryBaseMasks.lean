-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCarriedMasks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryThirdAssignedChanges
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Base overlap and component masks of copied lift-first histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

private theorem rootedFaceCopy_component {L α α' : Type} [AddCommGroup L]
    {G G' : L →+ Cube} {W : Set HexVertex} {t : Cube}
    {J : SimpleGraph α} {J' : SimpleGraph α'} (e : J ≃g J')
    (M : α → Set OrientedReferenceFace) (M' : α' → Set OrientedReferenceFace)
    (copy : ∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W t
      (cylOrientedFace G '' M d) (cylOrientedFace G' '' M' (e d)))
    (C : J.ConnectedComponent) :
    AuxiliaryLiftFirstRootedFaceCopy G G' W t
      (cylOrientedFace G '' ⋃ d ∈ C.supp, M d)
      (cylOrientedFace G' '' ⋃ d ∈ (e.connectedComponentEquiv C).supp, M' d) := by
  choose F hF hM hM' using copy
  have hs (d : α) : e d ∈ (e.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  refine ⟨⋃ d ∈ C.supp, F d, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hf
    exact hF d f hd
  · simp only [Set.image_iUnion, hM]
  · conv_lhs => simp only [Set.image_iUnion]
    ext q
    constructor
    · intro hq
      obtain ⟨d', hd', hq⟩ := Set.mem_iUnion₂.mp hq
      obtain ⟨d, rfl⟩ := e.toEquiv.surjective d'
      change q ∈ cylOrientedFace G' '' M' (e d) at hq
      rw [hM'] at hq
      obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hq
      exact ⟨_, ⟨f, Set.mem_iUnion₂.mpr ⟨d, (hs d).mp hd', hf⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨d, hd, hf⟩ := Set.mem_iUnion₂.mp hf
      refine Set.mem_iUnion₂.mpr ⟨e d, (hs d).mpr hd, ?_⟩
      rw [hM']
      exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩

private theorem overlap_of_orbit_overlap {L : Type} [AddCommGroup L]
    {G : L →+ Cube} {F D : Set OrientedReferenceFace}
    (hF : ∀ p f, f ∈ F → orientedFaceShift (G p) f ∈ F) :
    (F ∩ D).Nonempty ↔ ((cylOrientedFace G '' F) ∩ (cylOrientedFace G '' D)).Nonempty := by
  constructor
  · rintro ⟨q, hq, hq'⟩
    exact ⟨_, ⟨q, hq, rfl⟩, ⟨q, hq', rfl⟩⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, q, hq, he⟩
    obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G q f).mp he
    exact ⟨_, hF p f hf, hq⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The assigned base masks are saturated by physical periods. -/
theorem liftFirst_baseAssigned_shift (d : CylLiftFirstInterfaceBaseObject X.history.lower X.history.verticalDefects)
    (p : L) (f : OrientedReferenceFace)
    (hf : f ∈ cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects d) :
    orientedFaceShift (G p) f ∈
      cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects d := by
  rcases d with C | d
  · obtain ⟨d, hd, hdf⟩ := Set.mem_iUnion₂.mp
      (show f ∈ cylLiftFirstHistoryFootprint X.history.lower C from hf)
    exact Set.mem_iUnion₂.mpr ⟨d, hd, liftFirst_assignedFootprint_shift_mem
      X.history.lower (auxiliaryReference_periodic S) p d f hdf⟩
  · exact (cylLiftFirstFaces_translate G 2 (auxiliaryReference S)
      (auxiliaryReference_periodic S) d.val.support p f).mpr hf

/-- The copied lower components and the third-stage owners induce a bijection
of the revised base overlap graphs and carry each base component's assigned
mask by a common lift of the window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_baseMasks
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
    let F := X.history.verticalDefects
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ (e₀ : CylHistoryOuterDefect H ≃ CylHistoryOuterDefect Y.history.lower)
        (e₁ : CylHistoryInnerDefect H ≃ CylHistoryInnerDefect Y.history.lower)
        (eLower : cylLiftFirstHistoryOverlapGraph H ≃g cylLiftFirstHistoryOverlapGraph Y.history.lower)
        (e₂ : ↥F ≃ ↥Y.history.verticalDefects)
        (eBase : cylLiftFirstInterfaceBaseOverlapGraph H F ≃g
          cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects),
        AuxiliaryLiftFirstChangedOwnerCopy W t e₀ ∧
        AuxiliaryLiftFirstChangedOwnerCopy W t e₁ ∧
        AuxiliaryLiftFirstChangedOwnerCopy W t e₂ ∧
        (∀ d, eLower d = Equiv.sumCongr e₀ e₁ d) ∧
        (∀ d, eBase d = Equiv.sumCongr eLower.connectedComponentEquiv e₂ d) ∧
        (∀ C, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' (cylLiftFirstInterfaceBaseFootprintComponents H F C).1)
          (cylOrientedFace G' '' (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower
            Y.history.verticalDefects (eBase.connectedComponentEquiv C)).1)) := by
  intro S' G' a b A B t W H F
  obtain ⟨Y, hH, hJ, hI, e₀, e₁, lower, change₀, change₁, eLower, hLower⟩ :=
    auxiliaryLiftFirst_historyCopy_carriedMasks X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨Z, hIZ, e₂, change₂, third⟩ :=
    auxiliaryLiftFirst_historyCopy_thirdAssignedMasks_with_changes X P hP root hM hW N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  let H' := Y.history.lower
  let F' := Y.history.verticalDefects
  let E := Equiv.sumCongr eLower.connectedComponentEquiv e₂
  have masks (d : CylLiftFirstInterfaceBaseObject H F) :
      AuxiliaryLiftFirstRootedFaceCopy G G' W t
        (cylOrientedFace G '' cylLiftFirstInterfaceBaseAssignedFootprint H F d)
        (cylOrientedFace G' '' cylLiftFirstInterfaceBaseAssignedFootprint H' F' (E d)) := by
    rcases d with C | d
    · exact rootedFaceCopy_component eLower (cylLiftFirstHistoryAssignedFootprint H)
        (cylLiftFirstHistoryAssignedFootprint H') (fun d => hLower d ▸ lower d) C
    · exact third d
  let eBase : cylLiftFirstInterfaceBaseOverlapGraph H F ≃g
      cylLiftFirstInterfaceBaseOverlapGraph H' F' :=
    ⟨E, by
      intro d d'
      have hh := liftFirst_rootedFaceCopy_inter_nonempty_iff P hP root S.planeMatching S'.planeMatching
        hM hN t (masks d) (masks d')
      have hh₁ := overlap_of_orbit_overlap (D := cylLiftFirstInterfaceBaseAssignedFootprint H F d')
        (fun p f hf => liftFirst_baseAssigned_shift X d p f hf)
      have hh₂ := overlap_of_orbit_overlap (D := cylLiftFirstInterfaceBaseAssignedFootprint H' F' (E d'))
        (fun p f hf => liftFirst_baseAssigned_shift Y (E d) p f hf)
      exact and_congr E.injective.ne_iff (hh₁.trans (hh.trans hh₂.symm)).symm⟩
  exact ⟨Y, hH, hJ, hI, e₀, e₁, eLower, e₂, eBase, change₀, change₁, change₂, hLower, fun _ => rfl,
    rootedFaceCopy_component eBase (cylLiftFirstInterfaceBaseAssignedFootprint H F)
      (cylLiftFirstInterfaceBaseAssignedFootprint H' F') masks⟩

end TiltedIsing.Impl.RG
