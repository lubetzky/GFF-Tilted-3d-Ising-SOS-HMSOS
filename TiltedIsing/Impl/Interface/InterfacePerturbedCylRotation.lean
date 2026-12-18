-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylReplacementPatch
public import TiltedIsing.Impl.Sos.ActualLayerPlaquetteCarrier

/-! # Rotating the sorting coordinate of the cylinder of `P` to the vertical

For `i : Fin 3` the rotation `axisRotateCube i` of the physical stack makes the sorting
coordinate `i` vertical; for a period map `P : Λ →+ ℤ³` the rotated period map
`cylRot i P = axisRotateCube i ∘ P` satisfies `CylAxisPeriods (cylRot i P) 2 = CylAxisPeriods P i`
*definitionally*, so the transverse tori agree without a cast. This module records the
configuration-level dictionary between the frame of `P` and the frame of `cylRot i P`: periodicity,
fibre ends, monotonicity, the sorting map, the disagreement support, the oriented-face orbits and
the energy (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: the sorting fibres in the direction `i` over the
period lattice `Γ_M` are the vertical fibres after the coordinate change). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- The coordinate rotation making the sorting coordinate `i` vertical, as an additive map. -/
def axisRotateHom (i : Fin 3) : Cube →+ Cube where
  toFun := axisRotateCube i
  map_zero' := by fin_cases i <;> rfl
  map_add' _ _ := by fin_cases i <;> rfl

/-- The direction label of a bond after the coordinate rotation of `axisRotateCube i`. -/
def axisRotateDirection (i j : Fin 3) : Fin 3 :=
  match i.val, j.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, _ => 1
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, _ => 1
  | _, _ => j

theorem axisRotateDirection_unrotate (i j : Fin 3) :
    axisRotateDirection i (sosAxisUnrotateDirection i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem axisUnrotateDirection_rotate (i j : Fin 3) :
    sosAxisUnrotateDirection i (axisRotateDirection i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem axisUnrotateCube_step (i j : Fin 3) (c : Cube) :
    axisUnrotateCube i (c + TiltedIsing.unitVec j) =
      axisUnrotateCube i c + TiltedIsing.unitVec (sosAxisUnrotateDirection i j) := by
  fin_cases i <;> fin_cases j <;> rcases c with ⟨x, y, z⟩ <;> rfl

theorem axisRotateCube_step (i j : Fin 3) (c : Cube) :
    axisRotateCube i (c + TiltedIsing.unitVec j) =
      axisRotateCube i c + TiltedIsing.unitVec (axisRotateDirection i j) := by
  fin_cases i <;> fin_cases j <;> rcases c with ⟨x, y, z⟩ <;> rfl

/-- The rotation of directions as an equivalence. -/
def axisRotateDirectionEquiv (i : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun := axisRotateDirection i
  invFun := sosAxisUnrotateDirection i
  left_inv j := axisUnrotateDirection_rotate i j
  right_inv j := axisRotateDirection_unrotate i j

/-- The period map of the cylinder read with the sorting coordinate `i` vertical. -/
def cylRot {Λ : Type} [AddCommGroup Λ] (i : Fin 3) (P : Λ →+ Cube) : Λ →+ Cube :=
  (axisRotateHom i).comp P

section Basic

variable {Λ : Type} [AddCommGroup Λ] (i : Fin 3) (P : Λ →+ Cube)

theorem axisProjection_two_rotate (c : Cube) :
    axisProjection 2 (axisRotateCube i c) = axisProjection i c := rfl

/-- The transverse period lattice of the rotated cylinder is that of direction `i`. -/
theorem cylAxisPeriods_cylRot : CylAxisPeriods (cylRot i P) 2 = CylAxisPeriods P i := rfl

theorem cylRot_range : (cylRot i P).range = P.range.map (axisRotateHom i) :=
  AddMonoidHom.range_comp _ _

theorem cylRot_apply (t : Λ) : cylRot i P t = axisRotateCube i (P t) := rfl

variable {i P}

/-- Periodicity of a configuration is preserved by the rotation. -/
theorem cylPeriodic_rot {σ : Cube → Bool} (h : CylPeriodic P σ) :
    CylPeriodic (cylRot i P) (axisRotatedConfig i σ) := by
  intro t c
  unfold axisRotatedConfig
  rw [cylRot_apply, axisUnrotateCube_add, axisUnrotateCube_axisRotateCube]
  exact h t _

/-- A fibre in direction `i` is determined by its transverse plane point. -/
theorem fiber_eq_sortingFiberBase (σ : Cube → Bool) (c : Cube) :
    fiber i σ c = fiber i σ (axisSortingFiberBase i (axisPlanePoint i c)) := by
  funext z
  fin_cases i <;> rcases c with ⟨x, y, w⟩ <;> rfl

/-- Fibre ends in direction `i` are vertical ends of the rotated configuration. -/
theorem hasVerticalEnds_rot {σ : Cube → Bool} (h : HasFiberEnds i σ) :
    HasVerticalEnds (axisRotatedConfig i σ) := by
  intro x
  rw [axisRotatedConfig_column]
  exact h _

/-- Monotonicity in the sorting direction is vertical monotonicity of the rotated configuration. -/
theorem antitoneIn_two_rot {σ : Cube → Bool} (h : AntitoneIn i σ) :
    AntitoneIn 2 (axisRotatedConfig i σ) := by
  intro c
  have hc : axisUnrotateCube i (stepCube c 2) = stepCube (axisUnrotateCube i c) i := by
    fin_cases i <;> rcases c with ⟨x, y, w⟩ <;> rfl
  change σ (axisUnrotateCube i (stepCube c 2)) ≤ σ (axisUnrotateCube i c)
  rw [hc]
  exact h _

/-- Sorting commutes with the coordinate rotation. -/
theorem tetris_two_rot (σ : Cube → Bool) :
    tetris 2 (axisRotatedConfig i σ) = axisRotatedConfig i (tetris i σ) := by
  funext c
  fin_cases i <;> rfl

/-- The disagreement support of sorting fibres is invariant under the rotation. -/
theorem axisDefectSupport_rot (σ φ : Cube → Bool) :
    axisDefectSupport 2 (axisRotatedConfig i σ) (axisRotatedConfig i φ) =
      axisDefectSupport i σ φ := by
  ext v
  fin_cases i <;> exact Iff.rfl

theorem axisPlanePoint_two_unrotate (c : Cube) :
    axisPlanePoint 2 c = axisPlanePoint i (axisUnrotateCube i c) := by
  fin_cases i <;> rfl

/-- The face map of the rotation, in the direction from the rotated frame to the frame of `P`. -/
def faceUnrot (i : Fin 3) (f : OrientedReferenceFace) : OrientedReferenceFace :=
  ((axisUnrotateCube i f.1.1, sosAxisUnrotateDirection i f.1.2), f.2)

/-- A face of the rotated reference lies in the rotated footprint exactly when its unrotation lies
in the footprint of the original frame. -/
theorem mem_axisReferenceFootprint_rot_iff (σ : Cube → Bool) (N : Set Square)
    (f : OrientedReferenceFace) :
    f ∈ axisReferenceFootprint 2 (axisRotatedConfig i σ) N ↔
      faceUnrot i f ∈ axisReferenceFootprint i σ N := by
  rcases f with ⟨⟨c, j⟩, b⟩
  change ((axisRotatedConfig i σ c ≠ axisRotatedConfig i σ (c + TiltedIsing.unitVec j)) ∧
        axisRotatedConfig i σ c = b) ∧ axisPlanePoint 2 c ∈ N ∧
      axisPlanePoint 2 (c + TiltedIsing.unitVec j) ∈ N ↔
    ((σ (axisUnrotateCube i c) ≠ σ (axisUnrotateCube i c +
        TiltedIsing.unitVec (sosAxisUnrotateDirection i j))) ∧ σ (axisUnrotateCube i c) = b) ∧
      axisPlanePoint i (axisUnrotateCube i c) ∈ N ∧
      axisPlanePoint i (axisUnrotateCube i c +
        TiltedIsing.unitVec (sosAxisUnrotateDirection i j)) ∈ N
  unfold axisRotatedConfig
  rw [axisUnrotateCube_step, axisPlanePoint_two_unrotate (i := i) c,
    axisPlanePoint_two_unrotate (i := i) (c + TiltedIsing.unitVec j), axisUnrotateCube_step]

theorem faceUnrot_injective : Function.Injective (faceUnrot i) := by
  rintro ⟨⟨c, j⟩, b⟩ ⟨⟨c', j'⟩, b'⟩ h
  simp only [faceUnrot, Prod.mk.injEq] at h
  obtain ⟨⟨hc, hj⟩, hb⟩ := h
  have hj' : j = j' := by
    have := congrArg (axisRotateDirection i) hj
    rwa [axisRotateDirection_unrotate, axisRotateDirection_unrotate] at this
  have hc' : c = c' := by
    have := congrArg (axisRotateCube i) hc
    rwa [axisRotateCube_axisUnrotateCube, axisRotateCube_axisUnrotateCube] at this
  rw [hj', hc', hb]

end Basic

section Orbits

variable {Λ : Type} [AddCommGroup Λ] {i : Fin 3} (P : Λ →+ Cube)

/-- The cube quotient of the frame of `P` is that of the rotated frame. -/
def cylRotQuotientEquiv (i : Fin 3) :
    (Cube ⧸ P.range) ≃+ (Cube ⧸ (cylRot i P).range) :=
  QuotientAddGroup.congr P.range (cylRot i P).range (sosAxisUnrotateEquiv i).symm (by
    rw [cylRot_range]
    rfl)

theorem cylRotQuotientEquiv_mk (x : Cube) :
    cylRotQuotientEquiv P i (QuotientAddGroup.mk x) = QuotientAddGroup.mk (axisRotateCube i x) :=
  rfl

/-- Oriented face orbits of the frame of `P` correspond to those of the rotated frame. -/
def cylRotOrbitEquiv (i : Fin 3) : CylOrientedFace P ≃ CylOrientedFace (cylRot i P) :=
  Equiv.prodCongr (Equiv.prodCongr (cylRotQuotientEquiv P i).toEquiv
    (axisRotateDirectionEquiv i)) (Equiv.refl _)

theorem cylRotOrbitEquiv_faceUnrot (f : OrientedReferenceFace) :
    cylRotOrbitEquiv P i (cylOrientedFace P (faceUnrot i f)) = cylOrientedFace (cylRot i P) f := by
  rcases f with ⟨⟨c, j⟩, b⟩
  change ((cylRotQuotientEquiv P i (QuotientAddGroup.mk (axisUnrotateCube i c)),
    axisRotateDirection i (sosAxisUnrotateDirection i j)), b) =
      ((QuotientAddGroup.mk c, j), b)
  rw [cylRotQuotientEquiv_mk, axisRotateCube_axisUnrotateCube, axisRotateDirection_unrotate]

end Orbits

section Energy

variable {Λ : Type} [AddCommGroup Λ] {i : Fin 3} (P : Λ →+ Cube)

/-- The energy of a configuration is invariant under the rotation of the frame. -/
theorem cylEnergy_rot (σ : Cube → Bool) :
    cylEnergy (cylRot i P) (axisRotatedConfig i σ) = cylEnergy P σ := by
  unfold cylEnergy
  let Θ : ((Cube ⧸ P.range) × Fin 3) ≃ ((Cube ⧸ (cylRot i P).range) × Fin 3) :=
    Equiv.prodCongr (cylRotQuotientEquiv P i).toEquiv (axisRotateDirectionEquiv i)
  have himg : (fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ (cylRot i P).range), b.2)) ''
      {b : Bond | axisRotatedConfig i σ b.1 ≠
        axisRotatedConfig i σ (b.1 + TiltedIsing.unitVec b.2)} =
      Θ '' ((fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
        {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}) := by
    ext ⟨m, j⟩
    constructor
    · rintro ⟨⟨c, j'⟩, hb, hbm⟩
      have hbm' : ((QuotientAddGroup.mk c : Cube ⧸ (cylRot i P).range), j') = (m, j) := hbm
      refine ⟨(QuotientAddGroup.mk (axisUnrotateCube i c), sosAxisUnrotateDirection i j'),
        ⟨(axisUnrotateCube i c, sosAxisUnrotateDirection i j'), ?_, rfl⟩, ?_⟩
      · change σ (axisUnrotateCube i c) ≠
          σ (axisUnrotateCube i c + TiltedIsing.unitVec (sosAxisUnrotateDirection i j'))
        have hb' : axisRotatedConfig i σ c ≠
            axisRotatedConfig i σ (c + TiltedIsing.unitVec j') := hb
        unfold axisRotatedConfig at hb'
        rwa [axisUnrotateCube_step] at hb'
      · rw [← hbm']
        change (cylRotQuotientEquiv P i (QuotientAddGroup.mk (axisUnrotateCube i c)),
          axisRotateDirection i (sosAxisUnrotateDirection i j')) = _
        rw [cylRotQuotientEquiv_mk, axisRotateCube_axisUnrotateCube,
          axisRotateDirection_unrotate]
    · rintro ⟨⟨m0, j0⟩, ⟨⟨c, j'⟩, hb, hbm⟩, hΘ⟩
      have hbm' : ((QuotientAddGroup.mk c : Cube ⧸ P.range), j') = (m0, j0) := hbm
      refine ⟨(axisRotateCube i c, axisRotateDirection i j'), ?_, ?_⟩
      · change axisRotatedConfig i σ (axisRotateCube i c) ≠
          axisRotatedConfig i σ (axisRotateCube i c +
            TiltedIsing.unitVec (axisRotateDirection i j'))
        unfold axisRotatedConfig
        rw [← axisRotateCube_step, axisUnrotateCube_axisRotateCube,
          axisUnrotateCube_axisRotateCube]
        exact hb
      · rw [← hΘ, ← hbm']
        rfl
  rw [himg, Set.ncard_image_of_injective _ Θ.injective]

end Energy


end
end TiltedIsing.Impl.Interface
end
