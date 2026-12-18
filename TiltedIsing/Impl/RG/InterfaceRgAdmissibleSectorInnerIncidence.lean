-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorInnerRows
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds

/-! # Exact row images of the retained auxiliary inner wall slices -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A retained inner wall incidence is precisely the contact image of its
full straight row. Every member of the actual quotient slice occurs, and
the row retains its length even when the slot wraps on the transverse
quotient (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_innerWallIncidence_eq_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : CylHistoryInnerDefect X.history.lower) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let P := auxiliaryPeriodMap S
    let rot := cylRotOrbitEquiv P 1
    let φ := auxiliaryReference S
    let slice := {q ∈ rot '' (cylOrientedFace P ''
      (cylHistoryInnerFootprint X.history.lower d ∩ orientedReferenceFaces φ)) |
        cylVerticalFaceIndex q = (QuotientAddGroup.mk x, verticalWallNormal w)}
    let contact := fun q => (U.auxiliaryPlaquetteEquiv s).symm
      (auxiliaryBondOrbitEquiv S (rot.symm q).1)
    ∃ J : StraightRow,
      ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s φ),
        contact '' slice = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S P rot φ slice contact
  let P' := cylRot 1 P
  let N := nbhd2 (cylAxisSupportLift P 1 d.val.support)
  let φ' := axisRotatedConfig 1 φ
  let H := axisRotatedConfig 1 X.history.lower.intermediate
  let y := verticalNeighbor x w
  let a := max (TiltedIsing.columnHeight φ' y) (TiltedIsing.columnHeight H y)
  let b := min (TiltedIsing.columnHeight φ' x) (TiltedIsing.columnHeight H x)
  obtain ⟨J, hlen, f, hf, htile⟩ := auxiliaryHistory_innerWall_tile_row U s X d x w
  change J.length = (if x ∈ N ∧ y ∈ N then (b - a).toNat else 0) at hlen
  let face (z : ℤ) : OrientedReferenceFace := (((x.1, x.2, z), verticalWallNormal w), true)
  have hslice : slice = (fun z => cylOrientedFace P' (face z)) ''
      {z ∈ (Finset.Ico a b : Set ℤ) | x ∈ N ∧ y ∈ N} :=
    auxiliaryHistory_innerRetainedWall_quotient X d x w
  have hcontact (k : Fin J.length) :
      contact (cylOrientedFace P' (face (a + k.val))) = (f k).val := by
    dsimp only [contact]
    rw [← cylRotOrbitEquiv_faceUnrot P (face (a + k.val))]
    change (U.auxiliaryPlaquetteEquiv s).symm
      (auxiliaryBondOrbitEquiv S ((rot.symm (rot (cylOrientedFace P
        (faceUnrot 1 (face (a + k.val)))))).1)) = (f k).val
    rw [Equiv.symm_apply_apply]
    apply (U.auxiliaryPlaquetteEquiv s).injective
    rw [Equiv.apply_symm_apply, hf k]
    rfl
  refine ⟨J, f, ?_, htile⟩
  rw [hslice]
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨hz', hN⟩ := hz
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hz'
    let k : Fin J.length := ⟨(z - a).toNat, by
      rw [hlen, ite_eq_left hN]
      omega⟩
    have hk : a + (k.val : ℤ) = z := by
      dsimp only [k]
      omega
    refine ⟨k, ?_⟩
    change (f k).val = contact (cylOrientedFace P' (face z))
    rw [← hcontact k, hk]
  · rintro ⟨k, rfl⟩
    have hN : x ∈ N ∧ y ∈ N := by
      by_contra h
      have hk := k.isLt
      rw [ite_eq_right h] at hlen
      omega
    refine ⟨cylOrientedFace P' (face (a + k.val)), ⟨a + k.val, ⟨?_, hN⟩, rfl⟩, hcontact k⟩
    apply Finset.mem_Ico.mpr
    have hk := k.isLt
    rw [ite_eq_left hN] at hlen
    omega

end
end TiltedIsing.Impl.RG
