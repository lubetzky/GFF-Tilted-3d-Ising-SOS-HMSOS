-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Naturality for the projected Gaussian readout -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann PowerSeries

/-- The external Gaussian functional commutes with a linear map of the retained generators. -/
theorem referenceLatticeUV_externalCovarianceFunctional_map_prodMap {n d e : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prodMap t) F) =
      ExteriorAlgebra.map t (externalCovarianceFunctional C F) := by
  let φ : GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GeneratorSpace n × GeneratorSpace e :=
    LinearMap.id.prodMap t
  have hinl : φ.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e) := by
    ext x <;> simp [φ]
  have hinr : φ.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e)).comp t := by
    ext x <;> simp [φ]
  have hinl_apply (X : Algebra n) :
      ExteriorAlgebra.map φ (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e)) X := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl]
  have hinr_apply (X : Algebra d) :
      ExteriorAlgebra.map φ (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e))
          (ExteriorAlgebra.map t X) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinr,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have he : (externalCovarianceFunctional (d := e) C).comp (ExteriorAlgebra.map φ).toLinearMap =
      (ExteriorAlgebra.map t).toLinearMap.comp (externalCovarianceFunctional (d := d) C) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, v, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul,
      hinl_apply, hinr_apply, externalCovarianceFunctional_separated, map_smul]
  exact LinearMap.congr_fun he F

/-- The external substitution with retained-generator map `P` factors through the identity
substitution. -/
theorem referenceLatticeUV_externalSubstitution_eq_map_id {n d : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (x : Algebra n) :
    referenceUV_externalSubstitution P x =
      ExteriorAlgebra.map (LinearMap.id.prodMap P)
        (referenceUV_externalSubstitution LinearMap.id x) := by
  have hφ : (LinearMap.id.prodMap P).comp
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n) +
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)).comp LinearMap.id) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P := by
    ext z <;> simp
  unfold referenceUV_externalSubstitution
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hφ]

/-! ## The ordinary logarithm coefficient -/

/-- An algebra map commutes with the ordinary logarithm coefficient. -/
theorem referenceLatticeUV_firstSourceOrdinaryLogCoefficient_map_algHom {B B' : Type*} [Ring B] [Algebra ℂ B]
    [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B') (f : PowerSeries B) (n : ℕ) :
    φ (firstSourceOrdinaryLogCoefficient f n) =
      firstSourceOrdinaryLogCoefficient (PowerSeries.map φ.toRingHom f) n := by
  unfold firstSourceOrdinaryLogCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]
  congr 1
  rw [show (PowerSeries.map φ.toRingHom f - 1) ^ r = PowerSeries.map φ.toRingHom ((f - 1) ^ r) by
    rw [RingHom.map_pow, RingHom.map_sub, RingHom.map_one], PowerSeries.coeff_map]
  rfl

/-- Repeated Gaussian cumulants commute with a change of retained generators.
This applies to any covariance and any finite-dimensional infrared projection. -/
theorem referenceLatticeUV_repeatedCumulant_map {n d e m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
        (fun _ : Fin m => ExteriorAlgebra.map (LinearMap.id.prodMap t) X) =
      ExteriorAlgebra.map t (gaussianCovarianceJointCumulant C (fun _ : Fin m => X)) := by
  have hseries : PowerSeries.map (ExteriorAlgebra.map t).toRingHom
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X) =
      firstSourceExternalMomentSeries (externalCovarianceFunctional C)
        (ExteriorAlgebra.map (LinearMap.id.prodMap t) X) := by
    ext k
    rw [PowerSeries.coeff_map]
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow,
      referenceLatticeUV_externalCovarianceFunctional_map_prodMap]
    change (ExteriorAlgebra.map t) _ = _
    rw [map_smul]
  rw [firstSourceGaussianRepeatedCumulant_log_coefficient,
    firstSourceGaussianRepeatedCumulant_log_coefficient, map_smul,
    referenceLatticeUV_firstSourceOrdinaryLogCoefficient_map_algHom, hseries]

/-- Joint cumulants with independently labelled insertions commute with a change of
retained generators. This includes the polarized source and interaction insertions. -/
theorem referenceLatticeUV_jointCumulant_map {n d e : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I] (C : Matrix (Fin n) (Fin n) ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : I → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
        (fun i => ExteriorAlgebra.map (LinearMap.id.prodMap t) (X i)) =
      ExteriorAlgebra.map t (gaussianCovarianceJointCumulant C X) := by
  let f := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap t)
  have h (S : Finset I) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun i => f (X i))).prod =
        ExteriorAlgebra.map t (externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (f ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact referenceLatticeUV_externalCovarianceFunctional_map_prodMap C t _
  change gaussianCovarianceJointCumulant C (fun i => f (X i)) = _
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, h, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def]
  · simp

/-- The polarized cumulant after infrared projection is the projection of the
identity-substitution cumulant. -/
theorem referenceLatticeUV_jointCumulant_substitution_map {n d : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I] (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : I → Algebra n) :
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i)) =
      ExteriorAlgebra.map P (gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution LinearMap.id (X i))) := by
  have h : (fun i => referenceUV_externalSubstitution P (X i)) =
      (fun i => ExteriorAlgebra.map (LinearMap.id.prodMap P)
        (referenceUV_externalSubstitution LinearMap.id (X i))) := by
    funext i
    exact referenceLatticeUV_externalSubstitution_eq_map_id P (X i)
  rw [h]
  exact referenceLatticeUV_jointCumulant_map C P _

end TiltedIsing.Impl.RG
