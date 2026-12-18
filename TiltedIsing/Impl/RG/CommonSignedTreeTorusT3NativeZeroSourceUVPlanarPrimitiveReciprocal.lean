-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Summable reciprocal of a reduced finite-section Gaussian determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries
open scoped Matrix Matrix.Norms.Operator

private theorem nativeUVPlanarMatrixEntry_norm_le
    {I : Type*} [Fintype I] (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hRow : ‖A i j‖₊ ≤ ∑ k : I, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k : I => ‖A i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hSup : (∑ k : I, ‖A i k‖₊) ≤ Finset.univ.sup (fun l : I => ∑ k : I, ‖A l k‖₊) :=
    Finset.le_sup (f := fun l : I => ∑ k : I, ‖A l k‖₊) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.mpr (hRow.trans hSup)

private theorem nativeUVPlanarDet_summable
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I (PowerSeries ℂ))
    (hA : ∀ i j, Summable (fun n => ‖coeff n (A i j)‖)) :
    Summable (fun n => ‖coeff n A.det‖) := by
  classical
  have hMul (f g : PowerSeries ℂ)
      (hf : Summable (fun n => ‖coeff n f‖)) (hg : Summable (fun n => ‖coeff n g‖)) :
      Summable (fun n => ‖coeff n (f*g)‖) := by
    simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  have hProduct (σ : Equiv.Perm I) (V : Finset I) :
      Summable (fun n => ‖coeff n (∏ i ∈ V, A (σ i) i)‖) := by
    induction V using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      have hn₀ : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
      simp only [coeff_one, ite_eq_right hn₀, norm_zero]
    | insert i V hi ih =>
      rw [Finset.prod_insert hi]
      exact hMul _ _ (hA (σ i) i) ih
  have hSigned (σ : Equiv.Perm I) :
      Summable (fun n => ‖coeff n ((↑(Equiv.Perm.sign σ : ℤˣ) : PowerSeries ℂ) * (∏ i, A (σ i) i))‖) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa only [h, Units.val_one, Int.cast_one, one_mul] using hProduct σ Finset.univ
    · simpa only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, map_neg, norm_neg] using hProduct σ Finset.univ
  simp only [Matrix.det_apply', map_sum]
  exact (summable_sum (fun σ _ => hSigned σ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)

/-- A strict spatial row reserve gives an absolutely summable Taylor
reciprocal of the reduced finite-section determinant. The reciprocal
is the determinant of the geometric matrix series, with the identity
proved in the formal correction variable before evaluation at one. -/
theorem physicalT3_nativeUVPlanarReducedDetReciprocal_of_rowMass
    {I : Type*} [DecidableEq I] (a : I → I → ℂ) (V : Finset I)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (ha : ∀ x, Summable (fun y => ‖a x y‖))
    (hMass : ∀ x, (∑' y, ‖a x y‖) ≤ r) :
    let A : Matrix V V ℂ := Matrix.of (fun i j => a i.val j.val)
    let D : Matrix V V (PowerSeries ℂ) := 1 + (PowerSeries.X : PowerSeries ℂ) • A.map PowerSeries.C
    ∃ R : PowerSeries ℂ, R * D.det = 1 ∧
      Summable (fun n => ‖coeff n R‖) := by
  classical
  intro A D
  let G : Matrix V V (PowerSeries ℂ) :=
    Matrix.of (fun i j => PowerSeries.mk (fun n => ((-A)^n) i j))
  have hA : ‖-A‖ < 1 := by
    rw [norm_neg]
    exact (vacuumPlanar_spatialSection_norm_le a V hr ha hMass).trans_lt hr₁
  have hMassG (i j : V) : Summable (fun n => ‖coeff n (G i j)‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hA).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    simp only [G, Matrix.of_apply, coeff_mk]
    let hV : Nonempty V := ⟨i⟩
    exact (nativeUVPlanarMatrixEntry_norm_le _ i j).trans (norm_pow_le _ _)
  have hStep (n : ℕ) (i j : V) :
      coeff n ((G * A.map PowerSeries.C) i j) = ((-A)^n * A) i j := by
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, coeff_mul_C,
      G, Matrix.of_apply, coeff_mk]
  have hInv : G * D = 1 := by
    rw [show D = _ from rfl, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    have hOne : (1 : Matrix V V (PowerSeries ℂ)) i j = PowerSeries.C ((1 : Matrix V V ℂ) i j) := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    cases n with
    | zero =>
      simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, coeff_zero_X_mul,
        G, Matrix.of_apply, coeff_mk, pow_zero, add_zero, hOne, coeff_C, ite_true]
    | succ n =>
      simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, coeff_succ_X_mul,
        G, Matrix.of_apply, coeff_mk, hStep, hOne, coeff_C, Nat.succ_ne_zero, ite_false]
      rw [pow_succ, Matrix.mul_neg, Matrix.neg_apply, neg_add_cancel]
  exact ⟨G.det, by rw [← Matrix.det_mul, hInv, Matrix.det_one],
    nativeUVPlanarDet_summable G hMassG⟩

end TiltedIsing.Impl.RG.Packet3
