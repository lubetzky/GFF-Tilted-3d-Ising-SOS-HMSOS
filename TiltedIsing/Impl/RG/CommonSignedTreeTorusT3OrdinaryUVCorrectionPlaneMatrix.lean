-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainSectionWeight
import Mathlib.Tactic

/-! # The physical reciprocal insertion before restricting positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The original local compensator on the two jets at its common site. -/
@[expose] noncomputable def physicalT3UVLocalMatrix (P : PhysicalDispersionSetup)
    (b w : JetLeg) : ℂ :=
  ∑ j : Fin 2 × Option (Fin 2),
    if b = (jetBlackLabel j.1, JetMultiIndex.zero) ∧
       w = (jetWhiteLabel j.1,j.2.elim JetMultiIndex.zero JetMultiIndex.unit)
    then lastMode_compensatingJetCoefficient P j.1 j.2 else 0

/-- The displacement kernel of the two blocks of the physical reciprocal.
The on-site compensator puts the intermediate jet at the receiving site. -/
@[expose] noncomputable def physicalT3UVPlaneInsertion
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (black : Bool) (i j : JetLeg × Pt) : ℂ :=
  let C := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
  if black then -∑ b : JetLeg, C i (b,j.2) * physicalT3UVLocalMatrix P j.1 b
  else -∑ b : JetLeg, C (b,j.2) i * physicalT3UVLocalMatrix P b j.1

private theorem windowCompensator_eq_localMatrix
    {m : ℕ} (P : PhysicalDispersionSetup) {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (i j : Fin m) :
    vacuumPlanarSpatial_windowCompensator P V ix i j =
      if (ix i).2 = (ix j).2 then physicalT3UVLocalMatrix P (ix i).1 (ix j).1 else 0 := by
  classical
  simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, physicalT3UVLocalMatrix]
  by_cases h : (ix i).2 = (ix j).2
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (ix j).2]
    · rw [Matrix.single_apply]
      have hp :
          (ix.symm ((jetBlackLabel a.1,JetMultiIndex.zero), (ix j).2) = i ∧
           ix.symm ((jetWhiteLabel a.1,a.2.elim JetMultiIndex.zero JetMultiIndex.unit), (ix j).2) = j) ↔
          ((ix i).1 = (jetBlackLabel a.1,JetMultiIndex.zero) ∧
           (ix j).1 = (jetWhiteLabel a.1,a.2.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
        constructor
        · rintro ⟨hb,hw⟩
          exact ⟨(congrArg Prod.fst (ix.symm_apply_eq.mp hb)).symm,
            (congrArg Prod.fst (ix.symm_apply_eq.mp hw)).symm⟩
        · rintro ⟨hb,hw⟩
          exact ⟨ix.symm_apply_eq.mpr (Prod.ext hb.symm h.symm),
            ix.symm_apply_eq.mpr (Prod.ext hw.symm rfl)⟩
      exact ite_congr (propext hp) (fun _ => rfl) (fun _ => rfl)
    · intro x _ hx
      rw [Matrix.single_apply]
      exact ite_eq_right (fun ha => hx (congrArg Prod.snd (ix.symm_apply_eq.mp ha.2)))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro x _
    simp only [Matrix.single_apply, Equiv.symm_apply_eq, Prod.ext_iff]
    split_ifs with ha
    · exact (h (ha.1.2.symm.trans ha.2.2)).elim
    · rfl

/-- Restricting the displacement kernel to a complete jet section commutes with
forming either reciprocal insertion. The local partner of a retained leg is
already in the section. -/
theorem physicalT3_sectionNeumannInsertion_eq_plane
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (black : Bool) (i j : Fin m) :
    physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
        (vacuumPlanarSpatial_windowCompensator P V ix) black i j =
      physicalT3UVPlaneInsertion P O black
        (physicalT3CorrectionSectionCoord ix i) (physicalT3CorrectionSectionCoord ix j) := by
  classical
  rw [physicalT3_neumannInsertion_apply, ← (Equiv.sum_comp ix.symm)]
  simp only [physicalT3NeumannLink, windowCompensator_eq_localMatrix, Equiv.apply_symm_apply,
    vacuumPlanarSpatial_sectionCutoffMatrix, physicalT3CorrectionSectionCoord,
    physicalT3UVPlaneInsertion, Fintype.sum_prod_type]
  cases black <;> simp only [Bool.false_eq_true, ite_false, ite_true, mul_ite, mul_zero]
  all_goals
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro leg _
    apply Finset.sum_congr rfl
    intro jet _
    rw [Finset.sum_eq_single ((ix j).2)]
    · simp
    · intro x _ hx
      simp [hx, Ne.symm hx]
    · simp

/-- The displacement kernel on a pair of fixed jets before taking the charged wave. -/
@[expose] noncomputable def physicalT3UVPlaneInsertionAt
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (black : Bool) (i j : JetLeg) (x : Pt) : ℂ :=
  let C := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
  if black then -∑ b : JetLeg, C (i,x) (b,0) * physicalT3UVLocalMatrix P j b
  else -∑ b : JetLeg, C (b,x) (i,0) * physicalT3UVLocalMatrix P b j

/-- Translation identifies the displacement in each charged block. -/
theorem physicalT3_uvPlaneInsertion_eq_displacement
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (black : Bool) (i j : JetLeg × Pt) :
    physicalT3UVPlaneInsertion P O black i j =
      physicalT3UVPlaneInsertionAt P O black i.1 j.1 (if black then i.2-j.2 else j.2-i.2) := by
  let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  have ht (b w : JetLeg) (x y : Pt) :
      C.value (b,x) (w,y) = C.value (b,x-y) (w,0) := by
    simpa only [sub_add_cancel,zero_add] using C.translate y (b,x-y) (w,0)
  cases black <;>
    simp only [physicalT3UVPlaneInsertion, physicalT3UVPlaneInsertionAt, C, ht,
      Bool.false_eq_true, ite_false, ite_true, sub_zero]

/-- A nonzero insertion ends on the charge of its reciprocal block. -/
theorem physicalT3_uvPlaneInsertion_eq_zero_of_targetColor
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (black : Bool)
    (i j : JetLeg × Pt) (hj : decide (j.1.1.val % 2 = 0) ≠ black) :
    physicalT3UVPlaneInsertion P O black i j = 0 := by
  classical
  cases black
  · have hj' : j.1.1.val % 2 = 0 := by simpa using hj
    simp only [physicalT3UVPlaneInsertion, Bool.false_eq_true, ite_false]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro b _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨_,hw⟩
    have he := congrArg (fun p : JetLeg => p.1.val) hw
    change j.1.1.val = 2 * a.1.val + 1 at he
    omega
  · have hj' : j.1.1.val % 2 ≠ 0 := by simpa using hj
    simp only [physicalT3UVPlaneInsertion, ite_true]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro b _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨hb,_⟩
    have he := congrArg (fun p : JetLeg => p.1.val) hb
    change j.1.1.val = 2 * a.1.val at he
    omega

end TiltedIsing.Impl.RG.Packet3
