-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternalNaturality
import Mathlib.Tactic

/-! # Actual Gaussian cumulants on occurrence carriers

Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The covariance can be singular and
physical labels can repeat. Cumulants are still defined by actual normalized
Berezin moments, using the nonsingular doubled-kernel realization.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Dimers

/-- Lift physical occurrence insertions to the nonsingular doubled Berezin
realization, retaining the actual external algebra. -/
@[expose] noncomputable def gaussianOccurrenceLift {n d : ℕ} :
    GaussianExternalAlgebra n d →ₐ[ℂ] GaussianExternalAlgebra (n + n) d :=
  ExteriorAlgebra.map (gaussianExternalGeneratorMap (windowIndex n) (windowIndex n))

/-- The actual external-valued covariance functional is normalized Berezin
integration after lifting to the nonsingular doubled kernel. -/
theorem externalCovarianceFunctional_doubled {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : GaussianExternalAlgebra n d) :
    externalGaussianExpectation (windowGaussianKernel C.transpose)
      (windowGaussianKernel_det_ne_zero C.transpose) (gaussianOccurrenceLift F) =
      externalCovarianceFunctional C F := by
  rw [gaussianOccurrenceLift, externalGaussianExpectation_occurrence_lift]
  have hC : ((windowGaussianKernel C.transpose)⁻¹.transpose).submatrix
      (windowIndex n) (windowIndex n) = C := by
    ext i j
    simp [windowGaussianKernel_inv, windowGaussianInverse, windowIndex]
  rw [hC]

/-- Joint cumulant of actual Gaussian moments on an occurrence carrier.
Its defining functional is normalized Berezin integration, even at singular
covariance, rather than a forest projection. -/
@[expose] noncomputable def gaussianCovarianceJointCumulant {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) : Algebra d :=
  gaussianJointCumulant (windowGaussianKernel C.transpose)
    (windowGaussianKernel_det_ne_zero C.transpose) (fun i => gaussianOccurrenceLift (X i))

theorem gaussianOccurrenceLift_jointMoment {n d : ℕ} {V : Type*} [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : V → GaussianExternalAlgebra n d)
    (S : Finset V) :
    gaussianJointMoment (windowGaussianKernel C.transpose)
      (windowGaussianKernel_det_ne_zero C.transpose)
      (fun i => gaussianOccurrenceLift (X i)) S =
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod := by
  unfold gaussianJointMoment
  change externalGaussianExpectation _ _
    ((S.sort (· ≤ ·)).map (gaussianOccurrenceLift ∘ X)).prod = _
  rw [← List.map_map, ← map_list_prod, externalCovarianceFunctional_doubled]

/-- Identification of the actual cumulant with the replica mask projection,
including external coefficients, odd integrated parts and singular masks.
Only complete-vertex evenness and the structural occurrence support enter. -/
theorem gaussianCovarianceJointCumulant_eq_replica_of_supported
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N d : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (vertex : Fin N → V) (r : V → ℕ)
    (v : (i : V) → Fin (r i) → (GeneratorSpace N × GeneratorSpace d))
    (heven : ∀ i, Even (r i))
    (hsupport : ∀ i, ExteriorAlgebra.ιMulti ℂ (r i) (v i) ∈
      Submodule.span ℂ (gaussianExternalWordsOn {a | vertex a = i})) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)) =
      ∑ P : Setoid V, (wickPartitionCoefficient P : ℂ) •
        externalCovarianceFunctional
          (gaussianBlockMatrix (fun a => Quotient.mk P (vertex a))
            (fun a => Quotient.mk P (vertex a)) C)
          (((Finset.univ.sort (· ≤ ·)).map
            (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod) := by
  unfold gaussianCovarianceJointCumulant
  apply gaussianJointCumulant_eq_mobius_of_partition_moments
  intro P k e
  simp_rw [gaussianOccurrenceLift_jointMoment]
  have hf := externalCovarianceFunctional_partition_moments_of_supported
    C vertex r v heven (fun i => e (Quotient.mk P i)) hsupport
  have hmask : gaussianBlockMatrix
      ((fun i => e (Quotient.mk P i)) ∘ vertex)
      ((fun i => e (Quotient.mk P i)) ∘ vertex) C =
      gaussianBlockMatrix (fun a => Quotient.mk P (vertex a))
        (fun a => Quotient.mk P (vertex a)) C := by
    ext a b
    simp only [gaussianBlockMatrix, Function.comp_apply, Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl
  rw [hmask] at hf
  exact hf.symm

/-- At an invertible physical kernel the occurrence cumulant agrees with
the original actual Berezin cumulant on every insertion family. -/
theorem gaussianCovarianceJointCumulant_eq_gaussianJointCumulant
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant K⁻¹.transpose X = gaussianJointCumulant K hK X := by
  unfold gaussianCovarianceJointCumulant
  simp only [gaussianJointCumulant]
  simp_rw [gaussianOccurrenceLift_jointMoment, externalCovarianceFunctional_eq K hK]
  rfl

/-- Repeated physical field labels are handled by covariance pullback on
actual cumulants, before extraction of any external coefficient. -/
theorem gaussianCovarianceJointCumulant_naturality
    {n m d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin n → Fin m)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) (X i)) =
      gaussianCovarianceJointCumulant (C.submatrix b w) X := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) (X i))).prod =
      externalCovarianceFunctional (C.submatrix b w)
        ((S.sort (· ≤ ·)).map X).prod := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map
        (ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact LinearMap.congr_fun (externalCovarianceFunctional_naturality C b w) _
  unfold gaussianCovarianceJointCumulant
  simp only [gaussianJointCumulant]
  simp_rw [gaussianOccurrenceLift_jointMoment, hm]

end TiltedIsing.Impl.RG
