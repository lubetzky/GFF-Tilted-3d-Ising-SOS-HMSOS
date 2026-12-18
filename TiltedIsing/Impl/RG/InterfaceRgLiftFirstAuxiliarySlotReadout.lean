-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTileSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowCover
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles

/-! # Reading copied slots in the original sorting frames -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Rotation changes the normal label but preserves equality of the complete
transverse and normal indices. -/
theorem liftFirst_rotatedIndex_eq_iff {A : Type} [AddCommGroup A]
    (G : A →+ Cube) (i : Fin 3) (q r : CylOrientedFace G) :
    cylVerticalFaceIndex (cylRotOrbitEquiv G i q) =
        cylVerticalFaceIndex (cylRotOrbitEquiv G i r) ↔
      cylLiftFirstFaceIndex G i q = cylLiftFirstFaceIndex G i r := by
  obtain ⟨⟨q, j⟩, b⟩ := q
  obtain ⟨⟨r, k⟩, a⟩ := r
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
  change cylVerticalFaceIndex (cylOrientedFace (cylRot i G) ((axisRotateCube i x, axisRotateDirection i j), b)) =
    cylVerticalFaceIndex (cylOrientedFace (cylRot i G) ((axisRotateCube i y, axisRotateDirection i k), a)) ↔ _
  rw [cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk]
  change ((QuotientAddGroup.mk (axisProjection i x), axisRotateDirection i j) =
      (QuotientAddGroup.mk (axisProjection i y), axisRotateDirection i k)) ↔
    ((QuotientAddGroup.mk (axisProjection i x) : CylAxisSquareTorus G i), j) =
      (QuotientAddGroup.mk (axisProjection i y), k)
  constructor
  · intro h
    have hs := congrArg Prod.fst h
    have hn : axisRotateDirection i j = axisRotateDirection i k := congrArg Prod.snd h
    exact Prod.ext hs ((axisRotateDirectionEquiv i).injective hn)
  · intro h
    have hs := congrArg Prod.fst h
    have hn : j = k := congrArg Prod.snd h
    exact Prod.ext hs (congrArg (axisRotateDirection i) hn)

private theorem ownerIndex_eq_iff {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (d : AuxiliaryLiftFirstRawOwner X) (q r : CylOrientedFace (auxiliaryPeriodMap S)) :
    let i : Fin 3 := d.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
    auxiliaryOldOwnerSlot X d q = auxiliaryOldOwnerSlot X d r ↔
      cylLiftFirstFaceIndex (auxiliaryPeriodMap S) i q = cylLiftFirstFaceIndex (auxiliaryPeriodMap S) i r := by
  rcases d with (d | d) | d
  · exact liftFirst_rotatedIndex_eq_iff _ 0 q r
  · exact liftFirst_rotatedIndex_eq_iff _ 1 q r
  · obtain ⟨⟨q, j⟩, b⟩ := q
    obtain ⟨⟨r, k⟩, a⟩ := r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
    change cylVerticalFaceIndex (cylOrientedFace _ ((x, j), b)) =
      cylVerticalFaceIndex (cylOrientedFace _ ((y, k), a)) ↔ _
    rw [cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk]
    rfl

/-- The occupied physical indices and occupied sorting-frame indices
partition precisely the same retained reference orbits. -/
theorem auxiliaryLiftFirst_ownerSlotEquiv {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryLiftFirstRawOwner X) :
    let G := auxiliaryPeriodMap S
    let i : Fin 3 := d.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
    let V := auxiliaryLiftFirstRetainedOwnerFaces X d
    ∃ e : AuxiliaryLiftFirstOccupiedSlots G i V ≃
      Set.range (fun q : ↥V => auxiliaryOldOwnerSlot X d q.val),
      ∀ k, auxiliaryLiftFirstRetainedSlot X d (e k).val =
        {q ∈ V | cylLiftFirstFaceIndex G i q = k.val} := by
  intro G i V
  let f (q : ↥V) := cylLiftFirstFaceIndex G i q.val
  let g (q : ↥V) := auxiliaryOldOwnerSlot X d q.val
  have h (q r : ↥V) : f q = f r ↔ g q = g r :=
    (ownerIndex_eq_iff X d q.val r.val).symm
  let a (k : Set.range f) := k.property.choose
  have ha (k : Set.range f) : f (a k) = k.val := k.property.choose_spec
  let forward (k : Set.range f) : Set.range g := ⟨g (a k), Set.mem_range_self _⟩
  have hinj : Function.Injective forward := by
    intro u v huv
    exact Subtype.ext ((ha u).symm.trans (((h _ _).mpr (congrArg Subtype.val huv)).trans (ha v)))
  have hsurj : Function.Surjective forward := by
    rintro ⟨_, q, rfl⟩
    let k : Set.range f := ⟨f q, Set.mem_range_self q⟩
    exact ⟨k, Subtype.ext ((h _ _).mp (ha k))⟩
  refine ⟨Equiv.ofBijective forward ⟨hinj, hsurj⟩, fun k => ?_⟩
  ext q
  constructor
  · rintro ⟨hq, he⟩
    exact ⟨hq, ((h ⟨q, hq⟩ (a k)).mpr he).trans (ha k)⟩
  · rintro ⟨hq, he⟩
    exact ⟨hq, (h ⟨q, hq⟩ (a k)).mp (he.trans (ha k).symm)⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "G₀" => auxiliaryPeriodMap S₀
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- The face orbits of a complete sorting-frame slot are in bijection with
its torus tiles, with the same code as the contact faces. -/
theorem auxiliaryLiftFirst_ownerSlot_tileReadout (X : AuxiliaryInterfaceHistory S₀)
    (d : AuxiliaryLiftFirstRawOwner X) :
    let i : Fin 3 := d.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
    let V := auxiliaryLiftFirstRetainedOwnerFaces X d
    ∃ e : AuxiliaryLiftFirstOccupiedSlots G₀ i V ≃
      Set.range (fun q : ↥V => auxiliaryOldOwnerSlot X d q.val),
      ∀ k, let A := auxiliaryLiftFirstRetainedSlot X d (e k).val
        let T := auxiliaryLiftFirstSlotTiles S₀ i V k.val
        ∃ (f : A → ↥Ref) (E : A ≃ T),
          (∀ q, (f q).val = auxiliaryOldIncidenceContact U s q.val) ∧
          (∀ q, auxiliaryContactReferenceTile U s (f q) = (E q).val) := by
  intro i V
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_ownerSlotEquiv X d
  refine ⟨e, fun k => ?_⟩
  let A := auxiliaryLiftFirstRetainedSlot X d (e k).val
  let T := auxiliaryLiftFirstSlotTiles S₀ i V k.val
  have member (q : A) : auxiliaryOldIncidenceContact U s q.val ∈ Ref :=
    auxiliaryLiftFirstExpandedFaces_contact_subset U s X
      (Finset.mem_image_of_mem _ (auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded X d q.property.1))
  let f (q : A) : ↥Ref := ⟨auxiliaryOldIncidenceContact U s q.val, member q⟩
  have read (q : A) (z : OrientedReferenceFace) (hz : cylOrientedFace G₀ z = q.val) :
      auxiliaryContactReferenceTile U s (f q) =
        projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (plaquetteEdge z.1.1 z.1.2) := by
    obtain ⟨w, hw, hwq⟩ := q.property.1.2
    have h := (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) w hw).2
    have hf := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ h (f q) (by
      change U.auxiliaryPlaquetteEquiv s (auxiliaryOldIncidenceContact U s q.val) = _
      rw [← hwq]
      exact Equiv.apply_symm_apply _ _)
    exact hf.trans (liftFirst_tile_of_orbit_eq w z (hwq.trans hz.symm))
  have hmem (q : A) : auxiliaryContactReferenceTile U s (f q) ∈ T := by
    obtain ⟨z, hz, hq⟩ := q.property.1.2
    have hm := q.property
    change q.val ∈ auxiliaryLiftFirstRetainedSlot X d (e k).val at hm
    rw [he k] at hm
    exact ⟨z, ⟨hq.symm ▸ hm.1, hq.symm ▸ hm.2⟩, (read q z hq).symm⟩
  let code (q : A) : T := ⟨auxiliaryContactReferenceTile U s (f q), hmem q⟩
  have hinj : Function.Injective code := by
    intro q r h
    have hr := congrArg (fun x : ↥Ref => x.val)
      ((auxiliaryContactReferenceTile U s).injective (congrArg Subtype.val h))
    have hb := (auxiliaryBondOrbitEquiv S₀).injective
      ((U.auxiliaryPlaquetteEquiv s).symm.injective hr)
    obtain ⟨z, hz, hzq⟩ := q.property.1.2
    obtain ⟨w, hw, hwr⟩ := r.property.1.2
    apply Subtype.ext
    exact Prod.ext hb (hzq ▸ hwr ▸
      ((orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) z hz).1.trans
        (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) w hw).1.symm))
  have hsurj : Function.Surjective code := by
    rintro ⟨_, z, hz, rfl⟩
    let q : A := ⟨cylOrientedFace G₀ z, by
      change _ ∈ auxiliaryLiftFirstRetainedSlot X d (e k).val
      rw [he k]
      exact hz⟩
    exact ⟨q, Subtype.ext (read q z rfl)⟩
  exact ⟨f, Equiv.ofBijective code ⟨hinj, hsurj⟩, fun _ => rfl, fun _ => rfl⟩

end
end TiltedIsing.Impl.RG
