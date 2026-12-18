-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerMasks
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement

/-! # Placing each revised lower owner on a prescribed pattern lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

private theorem owner_hasRoot_on_lift {i : Fin 3} {σ ρ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} (hF : CylAxisDefectFamilySeparated F)
    (hσ : σ = combineCylAxisDefectFamily G i ρ F hF)
    (hpσ : CylPeriodic G σ) (hpρ : CylPeriodic G ρ)
    (d : ↥F) (hd : d.val.support.Nonempty)
    (P : TorusPartialMatching L) (root : P.liftSupport)
    (anchor : ∀ r ∈ cylAxisSupportLift G i d.val.support, ∃ root' : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root') ∧
      (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
        σ c ≠ ρ c → IsWCube (P.liftComponent root') c))
    (place : ∀ c, σ c ≠ ρ c → ∃ p : L, IsWCube (P.liftComponent root) (c + G p)) :
    ∃ r ∈ cylAxisSupportLift G i d.val.support,
      (∀ f ∈ cylLiftFirstComponentFaces G i ρ d.val.support r,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
        σ c ≠ ρ c → IsWCube (P.liftComponent root) c) := by
  obtain ⟨q, hq⟩ := hd
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q
  have hs : a ∈ cylAxisSupportLift G i d.val.support := by
    change QuotientAddGroup.mk a ∈ d.val.support
    rwa [ha]
  rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hs
  obtain ⟨c, hc, hca⟩ := hs
  have hc' : σ c ≠ ρ c := by
    rw [hσ]
    exact cyl_patch_changed_spin_of_member F hF d.val d.property c hc
  obtain ⟨p, hp⟩ := place c hc'
  let c' := c + G p
  let r := axisPlanePoint i c'
  have hr : r ∈ cylAxisSupportLift G i d.val.support := by
    change (QuotientAddGroup.mk (axisProjection i (c + G p)) :
      CylAxisSquareTorus G i) ∈ d.val.support
    have he : (QuotientAddGroup.mk (axisProjection i (c + G p)) : CylAxisSquareTorus G i) =
        QuotientAddGroup.mk a := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      refine ⟨p, ?_⟩
      change axisProjection i c = a at hca
      rw [map_add, hca, add_sub_cancel_left]
      rfl
    rwa [he, ha]
  have hchange : σ c' ≠ ρ c' := by
    change σ (c + G p) ≠ ρ (c + G p)
    rwa [hpσ p c, hpρ p c]
  obtain ⟨root', hfaces, hchanges⟩ := anchor r hr
  have hv := hchanges c' (show r ∈ cylLiftedSupportComponent G i d.val.support r from
    ⟨hr, .refl⟩) hchange 0
  have hh := hv.2.trans (hp 0).2.symm
  have he : P.liftComponent root' = P.liftComponent root := by
    ext v
    exact ⟨fun h => ⟨h.1, hh.symm.trans h.2⟩, fun h => ⟨h.1, hh.trans h.2⟩⟩
  exact ⟨r, hr, he ▸ hfaces, he ▸ hchanges⟩

/-- For each actual lower owner, a whole lifted component with its change
and complete mask has a representative on any chosen lift of the common
pattern. This holds for both the reference and the intermediate sorting graph. -/
theorem auxiliaryLiftFirst_lowerOwners_haveRoot_on_lift
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (h₃ : AuxiliarySectorVerticalActive S) :
    let W := P.liftComponent root
    let R := auxiliaryReference S
    let H := X.history.lower.intermediate
    let J := X.history.lower.finalSurface
    (∀ d : ↥X.history.lower.outerDefects,
      ∃ r ∈ cylAxisSupportLift G 0 d.val.support,
        (∀ f ∈ cylLiftFirstComponentFaces G 0 R d.val.support r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
        (∀ c, axisPlanePoint 0 c ∈ cylLiftedSupportComponent G 0 d.val.support r →
          H c ≠ R c → IsWCube W c)) ∧
    (∀ d : ↥X.history.lower.innerDefects,
      ∃ r ∈ cylAxisSupportLift G 1 d.val.support,
        (∀ f ∈ cylLiftFirstComponentFaces G 1 H d.val.support r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
        (∀ c, axisPlanePoint 1 c ∈ cylLiftedSupportComponent G 1 d.val.support r →
          J c ≠ H c → IsWCube W c)) := by
  intro W R H J
  constructor
  · intro d
    exact owner_hasRoot_on_lift X.history.lower.outerSeparated X.history.lower.intermediateIsPatch
      X.history.lower.intermediatePeriodic.1 (auxiliaryReference_periodic S) d
      (X.history.lower.outerSupportsNonempty d.val d.property) P root
      (fun _ hr => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr)
      (liftFirst_stageChange_lifts X P hP root hW H (Or.inl rfl))
  · intro d
    refine owner_hasRoot_on_lift X.history.lower.innerSeparated X.history.lower.finalIsPatch
      X.history.lower.finalPeriodic.1 X.history.lower.intermediatePeriodic.1 d
      (X.history.lower.innerSupportsNonempty d.val d.property) P root
      (fun _ hr => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr) ?_
    intro c hc
    by_cases he : H c = R c
    · exact liftFirst_stageChange_lifts X P hP root hW J (Or.inr (Or.inl rfl)) c
        (fun hj => hc (hj.trans he.symm))
    · exact liftFirst_stageChange_lifts X P hP root hW H (Or.inl rfl) c he

/-- Each third-stage owner also has a complete sorting collar and its
changed cubes on the prescribed diagonal component. -/
theorem auxiliaryLiftFirst_thirdOwner_haveRoot_on_lift
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (d : ↥X.history.verticalDefects) :
    ∃ r ∈ cylAxisSupportLift G 2 d.val.support,
      AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d r := by
  refine owner_hasRoot_on_lift X.history.verticalSeparated X.history.interfaceIsPatch
    X.history.interfaceAdmissible.1 X.history.lower.finalPeriodic.1 d
    (X.history.verticalNonempty d.val d.property) P root
    (fun _ hr => auxiliaryLiftFirst_third_diagonalComponent X P hW d hr) ?_
  intro c hc
  by_cases he : X.history.lower.finalSurface c = auxiliaryReference S c
  · exact liftFirst_stageChange_lifts X P hP root hW X.history.interface (Or.inr (Or.inr rfl)) c
      (fun hj => hc (hj.trans he.symm))
  · exact liftFirst_stageChange_lifts X P hP root hW X.history.lower.finalSurface
      (Or.inr (Or.inl rfl)) c he

end TiltedIsing.Impl.RG
