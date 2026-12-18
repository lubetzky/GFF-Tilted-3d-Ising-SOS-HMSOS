-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairQuadraticSample
import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-! # Quadratic absorption on a finite spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped Topology

private theorem vacuumPlanarMatrixAbsorption_of_det_ne_zero {n : ℕ}
    (C J : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n)
    (hC : C.det ≠ 0) (hA : (1 + J.transpose * C).det ≠ 0) :
    gaussianCovarianceFunctional C (X * bilinearExp n J) =
      (1 + J.transpose * C).det *
        gaussianCovarianceFunctional (C * (1 + J.transpose * C)⁻¹) X := by
  let A := 1 + J.transpose * C
  let K := C.transpose⁻¹
  have hCt : IsUnit C.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hK : IsUnit K.det := Matrix.isUnit_nonsing_inv_det _ hCt
  have hA' : (K + J) = K * A.transpose := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hCt, Matrix.one_mul]
  have hD : (K + J).det = K.det * A.det := by
    rw [hA', Matrix.det_mul, Matrix.det_transpose]
  have hKJ : (K + J).det ≠ 0 := hD.trans_ne (mul_ne_zero hK.ne_zero hA)
  have hCK : K⁻¹.transpose = C := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hCt, Matrix.transpose_transpose]
  have hCov : (K + J)⁻¹.transpose = C * A⁻¹ := by
    rw [hA', Matrix.mul_inv_rev, Matrix.transpose_mul, hCK, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]
  have ht := referenceLatticeGaussianExpectation_quadraticTilt K J hK.ne_zero X
  rw [isNilpotent_exp_eq_finiteExp _ (bilinearForm_pow_eq_zero J),
    ← bilinearExp_eq_finiteExp J (Nat.le_refl (n + 1)),
    (bilinearExp_commute J X).eq] at ht
  change _ = A.det * gaussianCovarianceFunctional (C * A⁻¹) X
  nth_rw 1 [← hCK]
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation K hK.ne_zero,
    gaussianExpectationLinearMap_apply, ht, add_comm J K,
    berezin_rewriting _ hKJ, hD]
  rw [← hCov, gaussianCovarianceFunctional_eq_gaussianExpectation _ hKJ,
    gaussianExpectationLinearMap_apply]
  field_simp [hK.ne_zero]

private theorem vacuumPlanarMatrix_inverse_continuousAt {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0) :
    ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹) M := by
  have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) := by fun_prop
  have hadj : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.adjugate) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.adjugate_apply]
    fun_prop
  have heq (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
      A⁻¹ = A.det⁻¹ • A.adjugate := by
    let u := isUnit_iff_ne_zero.mpr hA
    have h := Matrix.nonsing_inv_apply A u
    simpa only [Units.val_inv_eq_inv_val, IsUnit.unit_spec] using h
  refine ((hdet.continuousAt.inv₀ hM).smul hadj.continuousAt).congr ?_
  filter_upwards [hdet.continuousAt.eventually_ne hM] with A hA
  exact (heq A hA).symm

/-- Absorb a finite quadratic using black rows and white columns.
The original covariance may be singular, including when some jet
generators are redundant. -/
theorem vacuumPlanarMatrixAbsorption {n : ℕ}
    (C J : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n)
    (hA : (1 + J.transpose * C).det ≠ 0) :
    gaussianCovarianceFunctional C (X * bilinearExp n J) =
      (1 + J.transpose * C).det *
        gaussianCovarianceFunctional (C * (1 + J.transpose * C)⁻¹) X := by
  let C' (t : ℂ) := Matrix.scalar (Fin n) t + C
  let A (t : ℂ) := 1 + J.transpose * C' t
  have hC'0 : C' 0 = C := by simp [C']
  have hA0 : A 0 = 1 + J.transpose * C := by
    change 1 + J.transpose * C' 0 = _
    rw [hC'0]
  have hA0n : (A 0).det ≠ 0 := hA0 ▸ hA
  have hC' : Continuous C' := by
    unfold C'
    apply Continuous.add _ continuous_const
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      have he : (fun t : ℂ => Matrix.scalar (Fin n) t i i) = id := by
        funext t
        exact Matrix.diagonal_apply_eq _ _
      rw [he]
      exact continuous_id
    · simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
  have hAc : Continuous A := by unfold A; fun_prop
  have hAd : Continuous (fun t => (A t).det) := by fun_prop
  let P := (-C).charpoly
  have hP : P ≠ 0 := (Matrix.charpoly_monic (-C)).ne_zero
  let bad : Set ℂ := {t | P.IsRoot t} \ {0}
  have hbad : IsClosed bad := ((Polynomial.finite_setOfPred_isRoot hP).subset
    (Set.sdiff_subset : bad ⊆ {t | P.IsRoot t})).isClosed
  have havoid : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ bad :=
    mem_nhdsWithin_of_mem_nhds (hbad.isOpen_compl.mem_nhds (by simp [bad]))
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  have hDet : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (C' t).det ≠ 0 := by
    filter_upwards [havoid, hne] with t ht htn
    intro h
    apply ht
    refine ⟨?_, htn⟩
    change P.eval t = 0
    change (-C).charpoly.eval t = 0
    rw [Matrix.eval_charpoly, sub_neg_eq_add]
    exact h
  have hDa : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (A t).det ≠ 0 :=
    (hAd.continuousAt.eventually_ne hA0n).filter_mono nhdsWithin_le_nhds
  have he : (fun t => gaussianCovarianceFunctional (C' t) (X * bilinearExp n J)) =ᶠ[𝓝[≠] 0]
      (fun t => (A t).det * gaussianCovarianceFunctional (C' t * (A t)⁻¹) X) := by
    filter_upwards [hDet, hDa] with t hc ha
    exact vacuumPlanarMatrixAbsorption_of_det_ne_zero _ _ _ hc ha
  have hl := ((firstBulkGaussian_covariance_continuous (X * bilinearExp n J)).comp hC').continuousAt
    (x := (0 : ℂ))
  have hi : ContinuousAt (fun t => (A t)⁻¹) (0 : ℂ) :=
    (vacuumPlanarMatrix_inverse_continuousAt hA0n).comp hAc.continuousAt
  have hr : ContinuousAt (fun t => (A t).det * gaussianCovarianceFunctional (C' t * (A t)⁻¹) X)
      (0 : ℂ) :=
    hAd.continuousAt.mul ((firstBulkGaussian_covariance_continuous X).continuousAt.comp
      (hC'.continuousAt.mul hi))
  have h := tendsto_nhds_unique hl.continuousWithinAt (hr.continuousWithinAt.congr' he.symm)
  simpa only [Function.comp_apply, hC'0, hA0] using h

/-- When the compensator uses only a selected set of black generators,
the absorption denominator reduces to the matrix on those generators.
This keeps the derivative fields in the covariance and the resolvent
equation on the selected fields. -/
theorem vacuumPlanarMatrixAbsorption_factored {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (C : Matrix I I ℂ) (P : Matrix A I ℂ) (T : Matrix I A ℂ) :
    let A := 1 + (T * P) * C
    let D := 1 + (P * C) * T
    D.det ≠ 0 →
    A.det = D.det ∧
      P * (C * A⁻¹) = D⁻¹ * (P * C) := by
  intro A D hD
  have hdet : A.det = D.det := by
    change (1 + (T * P) * C).det = (1 + (P * C) * T).det
    rw [Matrix.mul_assoc T P C, Matrix.det_one_add_mul_comm]
  have hA := isUnit_iff_ne_zero.mpr (hdet.trans_ne hD)
  have hu := isUnit_iff_ne_zero.mpr hD
  have he : D * (P * C) = (P * C) * A := by
    change (1 + (P * C) * T) * (P * C) = (P * C) * (1 + (T * P) * C)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨hdet, ?_⟩
  calc
    P * (C * A⁻¹) = (P * C) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (D⁻¹ * D) * ((P * C) * A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = D⁻¹ * ((D * (P * C)) * A⁻¹) := by rw [Matrix.mul_assoc, Matrix.mul_assoc D]
    _ = D⁻¹ * (P * C) := by rw [he, Matrix.mul_nonsing_inv_cancel_right _ _ hA]

end TiltedIsing.Impl.RG.Packet3

