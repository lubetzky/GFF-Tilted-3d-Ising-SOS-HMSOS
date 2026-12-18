-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseSupports
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement

/-! # Actual sorting owners of the periodized history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

/-- Each cylindrical defect is represented by a whole planar star
component, with the same oriented reference mask on the selected lift. -/
def AuxiliaryLiftFirstReverseOwnerMask (i : Fin 3)
    {τ : Cube → Bool} (D : Finset (CylAxisDefect G i τ)) (ψ : Cube → Bool) (E : Set Square) : Prop :=
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  ∀ d : ↥D, ∃ r ∈ E,
    r ∈ cylAxisSupportLift G i d.val.support ∧
      cylLiftedSupportComponent G i d.val.support r = liftFirstSupportComponent E r ∧
      Set.BijOn q (liftFirstSupportComponent E r) d.val.support ∧
      cylOrientedFace G '' cylLiftFirstFaces G i τ d.val.support =
        cylOrientedFace G '' axisReferenceFootprint i ψ (nbhd2 (liftFirstSupportComponent E r))

private theorem reverseFamily_ownerMasks_of_collars (i : Fin 3)
    {A B ψ : Cube → Bool} (E : Set Square) (hp : CylPeriodic G B)
    (D : Finset (CylAxisDefect G i B)) (hD : CylAxisDefectFamilySeparated D)
    (hne : ∀ d ∈ D, d.support.Nonempty) (patch : A = combineCylAxisDefectFamily G i B D hD)
    (hdata : let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
      Set.InjOn q (nbhd2 E) ∧ axisDefectSupport i A B = cylAxisSupportLift G i (q '' E) ∧
      ∀ r ∈ E, cylLiftedSupportComponent G i (q '' E) r = liftFirstSupportComponent E r ∧
        axisReferenceFootprint i B (nbhd2 (cylLiftedSupportComponent G i (q '' E) r)) =
          axisReferenceFootprint i ψ (nbhd2 (liftFirstSupportComponent E r))) :
    AuxiliaryLiftFirstReverseOwnerMask i D ψ E := by
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  obtain ⟨inj, all, mask⟩ := hdata
  have represented (r : Square) :
      r ∈ cylAxisSupportLift G i (q '' E) ↔ ∃ d : ↥D, r ∈ cylAxisSupportLift G i d.val.support := by
    rw [← all, axisDefectSupport_eq_changedCube_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd, hs⟩ := cyl_patch_changed_spin_support D hD c (patch ▸ hc)
      exact ⟨⟨d, hd⟩, hs⟩
    · rintro ⟨d, hd⟩
      have hc : r ∈ axisDefectSupport i d.val.configuration B := d.val.supportLiftEq.symm ▸ hd
      rw [axisDefectSupport_eq_changedCube_image] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact ⟨c, patch.symm ▸ cyl_patch_changed_spin_of_member D hD d.val d.property c hc, rfl⟩
  intro d
  obtain ⟨z, hz⟩ := hne d.val d.property
  obtain ⟨r', hr'⟩ := QuotientAddGroup.mk_surjective z
  change q r' = z at hr'
  have hm : r' ∈ cylAxisSupportLift G i d.val.support := by
    change q r' ∈ d.val.support
    rwa [hr']
  obtain ⟨r, hr, he⟩ := (represented r').mpr ⟨d, hm⟩
  have hd : r ∈ cylAxisSupportLift G i d.val.support := by
    change q r ∈ d.val.support
    change q r = q r' at he
    rw [he]
    exact hm
  have component :
      cylLiftedSupportComponent G i d.val.support r = cylLiftedSupportComponent G i (q '' E) r := by
    have sub : cylAxisSupportLift G i d.val.support ⊆ cylAxisSupportLift G i (q '' E) :=
      fun r hr => (represented r).mpr ⟨d, hr⟩
    ext x
    constructor
    · intro h
      exact ⟨sub h.1, Relation.ReflTransGen.mono
        (fun _ _ he => ⟨sub he.1, sub he.2.1, he.2.2⟩) r x h.2⟩
    · rintro ⟨hmem, h⟩
      clear hmem
      induction h with
      | refl => exact ⟨hd, .refl⟩
      | @tail u v _ huv ih =>
        obtain ⟨e, hv⟩ := (represented v).mp huv.2.1
        have he : e = d := by
          by_contra hn
          exact hD d.val d.property e.val e.property (fun e => hn (Subtype.ext e.symm))
            (q u) ih.1 (q v) hv (Or.inr ⟨u, v, rfl, rfl, huv.2.2⟩)
        have hv' : v ∈ cylAxisSupportLift G i d.val.support := he ▸ hv
        exact ⟨hv', ih.2.tail ⟨ih.1, hv', huv.2.2⟩⟩
  have hK := component.trans (mask r hr).1
  have him := cylLiftedSupportComponent_image G i d.val.connected hd
  rw [hK] at him
  refine ⟨r, hr, hd, hK, ?_, ?_⟩
  · have sub : liftFirstSupportComponent E r ⊆ nbhd2 E :=
      fun _ h => mem_nbhd2_of_sqStarDist_le h.1 (by simp [sqStarDist_eq_supDist])
    exact ⟨(Set.mapsTo_image _ _).mono_right him.le, inj.mono sub,
      fun _ hx => him.symm ▸ hx⟩
  · rw [cylLiftFirstFaces_image_eq G i B hp d.val.connected hd]
    change cylOrientedFace G '' axisReferenceFootprint i B
      (nbhd2 (cylLiftedSupportComponent G i d.val.support r)) = _
    rw [component, (mask r hr).2]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- In an actual reverse periodization, every cylindrical owner has the
-- exact quotient support and raw mask of an entire planar component.
theorem auxiliaryLiftFirst_planarHistory_periodized_ownerMasks
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (X : AuxiliaryInterfaceHistory S)
    (hT : X.history.lower.intermediate = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate)
    (hF : X.history.lower.finalSurface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState)
    (hI : X.history.interface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin
      ⟨H.interface.val, H.interface_relative_finite⟩) :
    AuxiliaryLiftFirstReverseOwnerMask 0 X.history.lower.outerDefects φ.spin
        (axisDefectSupport 0 H.lower.intermediate.val φ.spin) ∧
      AuxiliaryLiftFirstReverseOwnerMask 1 X.history.lower.innerDefects H.lower.intermediate.val
        (axisDefectSupport 1 H.lower.finalState.val H.lower.intermediate.val) ∧
      AuxiliaryLiftFirstReverseOwnerMask 2 X.history.verticalDefects H.lower.finalState.val
        (axisDefectSupport 2 H.interface.val H.lower.finalState.val) := by
  obtain ⟨O, R, V⟩ := auxiliaryLiftFirst_planarHistory_periodized_supports P hP hM root ht H hφ hW
  have empty : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨φ.spin, by simp⟩ = ρ := by
    funext c
    simp [auxiliaryLiftFirstPeriodizeStage]
  refine ⟨reverseFamily_ownerMasks_of_collars 0 _ (auxiliaryReference_periodic S) _
      X.history.lower.outerSeparated X.history.lower.outerSupportsNonempty
      X.history.lower.intermediateIsPatch ?_,
    reverseFamily_ownerMasks_of_collars 1 _ X.history.lower.intermediatePeriodic.1 _
      X.history.lower.innerSeparated X.history.lower.innerSupportsNonempty X.history.lower.finalIsPatch ?_,
    reverseFamily_ownerMasks_of_collars 2 _ X.history.lower.finalPeriodic.1 _
      X.history.verticalSeparated X.history.verticalNonempty X.history.interfaceIsPatch ?_⟩
  · rw [hT]
    simpa only [empty] using O
  · rw [hT, hF]
    exact R
  · rw [hF, hI]
    exact V

end
end TiltedIsing.Impl.RG
