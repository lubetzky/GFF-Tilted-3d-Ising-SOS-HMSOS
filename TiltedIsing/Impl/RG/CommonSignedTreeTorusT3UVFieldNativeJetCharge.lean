-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorption
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Charge support of quotient-section receiving coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The onsite compensator has a black row and a white column in the
original quotient jet labels. -/
theorem uvFieldNativeSection_compensator_charge
    {T : RGTorusShape} {m : ℕ} (P : PhysicalDispersionSetup)
    (ix : Fin m ≃ JetLeg × Q[T]) (i j : Fin m)
    (h : (ix i).1.1.val % 2 ≠ 0 ∨ (ix j).1.1.val % 2 = 0) :
    uvFieldNativeSectionCompensator P ix i j = 0 := by
  simp only [uvFieldNativeSectionCompensator, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro w _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro x _
  rcases h with hi | hj
  · apply Matrix.single_apply_of_ne
    intro he
    have hh := congrArg (fun l : Fin m => (ix l).1.1.val % 2) he.1.symm
    exact hi (by simpa [jetBlackLabel] using hh)
  · apply Matrix.single_apply_of_ne
    intro he
    have hh := congrArg (fun l : Fin m => (ix l).1.1.val % 2) he.2.symm
    simp [jetWhiteLabel, hj] at hh

private theorem uvField_inverse_apply_of_column_zero
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : IsUnit (1 + A).det) (j : Fin m) (hj : ∀ i, A i j = 0) (i : Fin m) :
    (1 + A)⁻¹ i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j := by
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M i j)
    (Matrix.nonsing_inv_mul (1 + A) hA)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply] at h
  have hProd : ((1 + A)⁻¹ * A) i j = 0 := by
    simp only [Matrix.mul_apply, hj, mul_zero, Finset.sum_const_zero]
  simpa only [hProd, add_zero] using h

/-- Absorbing the compensator preserves the black and white receiving
slots on the complete quotient section. This is a support statement
before exterior emission and holds at every derivative label. -/
theorem uvFieldNativeSection_inverse_charge
    {T : RGTorusShape} {m : ℕ} (P : PhysicalDispersionSetup)
    (ix : Fin m ≃ JetLeg × Q[T]) (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (i j : Fin m) :
    let J := uvFieldNativeSectionCompensator P ix
    ((ix i).1.1.val % 2 = 0 → (ix j).1.1.val % 2 ≠ 0 →
      (1 + C * J.transpose)⁻¹ i j = 0) ∧
    ((ix i).1.1.val % 2 ≠ 0 → (ix j).1.1.val % 2 = 0 →
      (1 + J.transpose * C).transpose⁻¹ i j = 0) := by
  intro J
  have hB : IsUnit (1 + C * J.transpose).det := by
    rw [Matrix.det_one_add_mul_comm, isUnit_iff_ne_zero]
    exact hA
  have hTranspose : (1 + J.transpose * C).transpose = 1 + C.transpose * J := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAt : IsUnit (1 + C.transpose * J).det := by
    rw [← hTranspose, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact hA
  refine ⟨?_, ?_⟩
  · intro hi hj
    have hZero (k : Fin m) : (C * J.transpose) k j = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        uvFieldNativeSection_compensator_charge P ix j _ (Or.inl hj), J, mul_zero,
        Finset.sum_const_zero]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [uvField_inverse_apply_of_column_zero _ hB j hZero, Matrix.one_apply_ne hne]
  · intro hi hj
    have hZero (k : Fin m) : (C.transpose * J) k j = 0 := by
      simp only [Matrix.mul_apply,
        uvFieldNativeSection_compensator_charge P ix _ j (Or.inr hj), J, mul_zero,
        Finset.sum_const_zero]
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [hTranspose, uvField_inverse_apply_of_column_zero _ hAt j hZero,
      Matrix.one_apply_ne hne]

end TiltedIsing.Impl.RG.Packet3
