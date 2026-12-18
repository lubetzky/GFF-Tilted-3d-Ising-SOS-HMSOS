-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWallMask
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # The copied third-stage support over a diagonal lift

The periodized spin differences recover the union of translated individual
lifted supports before deciding their target component relation (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "G" => auxiliaryPeriodMap S

/-- The third-stage component of a supported root is assigned to this
diagonal lift by its actual sorting faces and its changed cubes. -/
def AuxiliaryLiftFirstThirdAnchored (W : Set HexVertex)
    (d : ↥X.history.verticalDefects) (a : Square) : Prop :=
  (∀ f ∈ cylLiftFirstComponentFaces G 2 X.history.lower.finalSurface d.val.support a,
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
  (∀ c : Cube, axisPlanePoint 2 c ∈ cylLiftedSupportComponent G 2 d.val.support a →
    X.history.interface c ≠ X.history.lower.finalSurface c → IsWCube W c)

private theorem liftComponent_eq_of_common {L : AddSubgroup HexCoord} (P : TorusPartialMatching L)
    (r₁ r₂ : P.liftSupport) {v : HexVertex}
    (h₁ : v ∈ P.liftComponent r₁) (h₂ : v ∈ P.liftComponent r₂) :
    P.liftComponent r₁ = P.liftComponent r₂ := by
  have h := h₁.2.trans h₂.2.symm
  ext w
  exact ⟨fun hw => ⟨hw.1, h.symm.trans hw.2⟩, fun hw => ⟨hw.1, h.trans hw.2⟩⟩

/-- Membership in the copied third-stage support is exactly membership in
one of the translated source pieces over the chosen diagonal component.
Every piece is tracked before selecting target edges. -/
theorem auxiliaryLiftFirst_thirdCopy_support
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : PeriodicHoneycombMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (a b : ℤ) (S' I' : Cube → Bool)
    (hcopy : ∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
      ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂, let x := c - matchingPeriodHom N p
        IsWCube (P.liftComponent root) x ∧
          X.history.interface (x - (a, a, a)) ≠ X.history.lower.finalSurface (x - (a, a, a)))
    (z : Square) :
    z ∈ axisDefectSupport 2 I' S' ↔
      ∃ (d : ↥X.history.verticalDefects) (r : Square),
        r ∈ cylAxisSupportLift G 2 d.val.support ∧
        AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d r ∧
        ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂,
          z - axisPlanePoint 2 ((a, a, a) - (b, b, b) + matchingPeriodHom N p) ∈
            cylLiftedSupportComponent G 2 d.val.support r := by
  let A : Cube := (a, a, a)
  let B : Cube := (b, b, b)
  let Q := matchingPeriodHom N
  have shift (c : Cube) (p : diagonalLattice S.n S.Θ₁ S.Θ₂) :
      axisPlanePoint 2 (c + A - B + Q p) - axisPlanePoint 2 (A - B + Q p) =
        axisPlanePoint 2 c := by
    rw [show c + A - B + Q p = c + (A - B + Q p) by abel,
      interfaceAxisPlanePoint_add, add_sub_cancel_right]
  have hA : diagProj A = 0 := by simp [A, diagProj]
  rw [axisDefectSupport_eq_changedCube_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : I' (y + B - B) ≠ S' (y + B - B) := by rwa [add_sub_cancel_right]
    obtain ⟨p, hp, hchange⟩ := (hcopy (y + B)).mp hy'
    let c := y + B - Q p - A
    have hc : IsWCube (P.liftComponent root) c := by
      intro j
      rw [← hexTri_vertical c A hA, show c + A = y + B - Q p from sub_add_cancel _ _]
      exact hp j
    have hpatch : combineCylAxisDefectFamily G 2 X.history.lower.finalSurface
        X.history.verticalDefects X.history.verticalSeparated c ≠ X.history.lower.finalSurface c :=
      X.history.interfaceIsPatch ▸ hchange
    obtain ⟨d, hd, hdc⟩ :=
      cyl_patch_changed_spin_support X.history.verticalDefects X.history.verticalSeparated c hpatch
    let r := axisPlanePoint 2 c
    have hr : r ∈ cylLiftedSupportComponent G 2 d.support r := ⟨hdc, .refl⟩
    obtain ⟨root', hf, hx⟩ :=
      auxiliaryLiftFirst_third_diagonalComponent X P hW ⟨d, hd⟩ hdc
    have he := liftComponent_eq_of_common P root' root (hx c hr hchange 0) (hc 0)
    refine ⟨⟨d, hd⟩, r, hdc, ⟨?_, ?_⟩, p, ?_⟩
    · simpa only [he] using hf
    · simpa only [he] using hx
    · have hyc : c + A - B + Q p = y := by dsimp [c]; abel
      rw [← hyc, shift]
      exact hr
  · rintro ⟨d, r, _, hd, p, hz⟩
    let x := z - axisPlanePoint 2 (A - B + Q p)
    have hx : x ∈ cylAxisSupportLift G 2 d.val.support := hz.1
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hx
    obtain ⟨c, hc, he⟩ := hx
    have hchange : X.history.interface c ≠ X.history.lower.finalSurface c := by
      rw [X.history.interfaceIsPatch]
      exact cyl_patch_changed_spin_of_member X.history.verticalDefects
        X.history.verticalSeparated d.val d.property c hc
    have hcw := hd.2 c (he.symm ▸ hz) hchange
    let y := c + A - B + Q p
    have hy : y + B - Q p = c + A := by dsimp [y]; abel
    refine ⟨y, ?_, ?_⟩
    · have h : I' (y + B - B) ≠ S' (y + B - B) := (hcopy (y + B)).mpr ⟨p, by
        rw [hy]
        constructor
        · intro j
          simpa only [hexTri_vertical c A hA] using hcw j
        · rwa [add_sub_cancel_right]⟩
      rwa [add_sub_cancel_right] at h
    · have hh : axisPlanePoint 2 y - axisPlanePoint 2 (A - B + Q p) =
          z - axisPlanePoint 2 (A - B + Q p) := (shift c p).trans he
      simpa only [sub_add_cancel] using congrArg (fun w => w + axisPlanePoint 2 (A - B + Q p)) hh

end TiltedIsing.Impl.RG
