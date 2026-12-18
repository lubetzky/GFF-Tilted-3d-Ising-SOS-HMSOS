-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLocalInput
import Mathlib.Tactic

/-! # The matrix of the same compensating jet on the finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

private theorem vacuumPlanarSpatial_quadratic_blackWhite
    (p : Fin 2 → ℝ × ℝ) (v b w : Fin 2) (j jb jw : JetMultiIndex)
    (x y : ℤ × ℤ) (c : ℂ) :
    (jetLocalQuadratic p v j c).value 2
      ![(jetBlackLabel b, jb), (jetWhiteLabel w, jw)] ![x,y] =
      if b = v ∧ w = v ∧ jb = JetMultiIndex.zero ∧ jw = j ∧ x = y then c else 0 := by
  have hbw : jetBlackLabel b ≠ jetWhiteLabel v := by
    intro h
    have hv := congrArg Fin.val h
    simp only [jetBlackLabel, jetWhiteLabel] at hv
    omega
  have hwb : jetWhiteLabel w ≠ jetBlackLabel v := by
    intro h
    have hv := congrArg Fin.val h
    simp only [jetBlackLabel, jetWhiteLabel] at hv
    omega
  have hblack : jetBlackLabel b = jetBlackLabel v ↔ b = v := by
    simp only [Fin.ext_iff, jetBlackLabel]
    omega
  have hwhite : jetWhiteLabel w = jetWhiteLabel v ↔ w = v := by
    simp only [Fin.ext_iff, jetWhiteLabel]
    omega
  have hdiag : (∀ i j : Fin 2, (![x,y] : Fin 2 → ℤ × ℤ) i = ![x,y] j) ↔ x = y := by
    constructor
    · intro h
      exact h 0 1
    · intro h i j
      subst y
      fin_cases i <;> fin_cases j <;> rfl
  let A : Fin 2 → JetLeg := ![(jetBlackLabel b, jb), (jetWhiteLabel w, jw)]
  let D : Matrix (Fin 2) (Fin 2) ℂ := fun i k => if A i = jetQuadraticWord v j k then 1 else 0
  have hdet : jetWordDelta (jetQuadraticWord v j) A =
      if (b = v ∧ jb = JetMultiIndex.zero) ∧ (w = v ∧ jw = j) then 1 else 0 := by
    rw [show jetWordDelta (jetQuadraticWord v j) A = D.det from rfl, Matrix.det_fin_two]
    simp only [D, A, jetQuadraticWord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.mk.injEq, hbw, hwb, false_and, ite_false, mul_zero, sub_zero, hblack, hwhite]
    by_cases hB : b = v ∧ jb = JetMultiIndex.zero <;>
      by_cases hW : w = v ∧ jw = j <;> simp only [hB, hW, and_self, and_false,
        false_and, ite_true, ite_false, mul_zero, mul_one]
  change (jetLocalQuadratic p v j c).value 2 A ![x,y] = _
  simp only [jetLocalQuadratic, JetKernel.onsite, Fin.cast_refl,
    Function.comp_id, hdiag, hdet]
  have hc : (b = v ∧ w = v ∧ jb = JetMultiIndex.zero ∧ jw = j ∧ x = y) ↔
      (b = v ∧ jb = JetMultiIndex.zero) ∧ (w = v ∧ jw = j) ∧ x = y := by
    tauto
  simp only [hc, dite_true]
  by_cases hB : b = v ∧ jb = JetMultiIndex.zero <;>
    by_cases hW : w = v ∧ jw = j <;> by_cases hxy : x = y <;> simp [hB, hW, hxy]

/-- A black-white entry of the finite compensator matrix is exactly the
ordered bilinear coefficient of the localized physical jet. No coordinate
restriction changes this entry once both positions belong to the section. -/
theorem vacuumPlanarSpatial_compensatingJet_matrixEntry
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (b w : Fin 2) (jb jw : JetMultiIndex) (x y : ℤ × ℤ) :
    (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2
      ![(jetBlackLabel b, jb), (jetWhiteLabel w, jw)] ![x,y] =
      if b = w ∧ x = y ∧ jb = JetMultiIndex.zero then
        ∑ t : Option (Fin 2), if jw = t.elim JetMultiIndex.zero JetMultiIndex.unit then
          lastMode_compensatingJetCoefficient P b t else 0
      else 0 := by
  classical
  rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
  simp only [JetKernel.finSum, Fintype.sum_prod_type, vacuumPlanarSpatial_quadratic_blackWhite]
  rw [Finset.sum_eq_single b]
  · by_cases hb : b = w <;> by_cases hxy : x = y <;> by_cases hj : jb = JetMultiIndex.zero <;>
      simp [hb, eq_comm (a := w) (b := b), hxy, hj]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

end TiltedIsing.Impl.RG.Packet3

