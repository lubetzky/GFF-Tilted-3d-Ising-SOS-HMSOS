-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import TiltedIsing.Impl.RG.DiracParityCovarianceChange
public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.Tactic

/-! # Scalar extraction and the sign of the covariance -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The empty external coordinate of a complete contracted word is the
scalar multilinear cumulant on the same physical insertions. -/
theorem referenceDensityCumulant_coord_empty_eq_scalar
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : V → Grassmann.Algebra n) :
    let ι := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C (ι ∘ X)) =
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C) X := by
  intro ι
  let Q := gaussianCovarianceFunctional C
  let W := externalCovarianceFunctional (d := d) C
  let A : ℂ →ₐ[ℂ] Grassmann.Algebra d := Algebra.ofId _ _
  have hm (S : Finset V) :
      W ((S.sort (· ≤ ·)).map (ι ∘ X)).prod =
        A (Q ((S.sort (· ≤ ·)).map X).prod) := by
    rw [← List.map_map, ← map_list_prod]
    change _ = algebraMap ℂ (Grassmann.Algebra d) _
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [map_one, mul_one] using externalCovarianceFunctional_separated C
      (((S.sort (· ≤ ·)).map X).prod) (1 : Grassmann.Algebra d)
  have hC : gaussianCovarianceJointCumulant C (ι ∘ X) =
      A (firstSourceCumulantMultilinear Q X) := by
    rw [← firstSourceCumulantMultilinear_gaussian]
    change firstSourceCumulantMultilinear W (ι ∘ X) = _
    unfold firstSourceCumulantMultilinear
    simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    split_ifs
    · rw [firstSourceBlockMomentMultilinear_apply, firstSourceBlockMomentMultilinear_apply,
        map_list_prod]
      simp only [List.map_ofFn, hm]
      rfl
    · simp
  rw [hC]
  change (monomialBasis d).coord ∅ (algebraMap ℂ (Grassmann.Algebra d) _) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← monomialBasis_empty, Module.Basis.coord_apply]
  simp
  rfl

/-- A rescaling of every generator by the imaginary unit turns the
negative covariance into the original scalar cumulant. The product of
the homogeneous vertex signs multiplies the full connected coefficient. -/
theorem referenceDensityCumulant_neg_covariance_of_vertexSigns
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : V → Grassmann.Algebra n) (a : V → ℂ)
    (hX : ∀ i, ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I id id) (X i) = a i • X i) :
    (∏ i, a i) * firstSourceCumulantMultilinear (gaussianCovarianceFunctional (-C)) X =
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C) X := by
  let Q := gaussianCovarianceFunctional C
  let W := gaussianCovarianceFunctional (-C)
  let S := ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I
    (id : Fin n → Fin n) id)
  have hC : Complex.I ^ 2 • (-C) = C := by simp [Complex.I_sq]
  have hmap := gaussianCovarianceFunctional_scalar_change C (-C) Complex.I hC
  have hm (K : Finset V) :
      W ((K.sort (· ≤ ·)).map (S ∘ X)).prod =
        Q ((K.sort (· ≤ ·)).map X).prod := by
    rw [← List.map_map, ← map_list_prod]
    exact LinearMap.congr_fun hmap _
  have he : firstSourceCumulantMultilinear W (S ∘ X) =
      firstSourceCumulantMultilinear Q X := by
    unfold firstSourceCumulantMultilinear
    simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    split_ifs
    · simp only [firstSourceBlockMomentMultilinear_apply, hm]
    · rfl
  have hx : S ∘ X = fun i => a i • X i := funext hX
  rw [hx, MultilinearMap.map_smul_univ] at he
  exact he

/-- Multiplication of every generator by the imaginary unit negates
one density, including its full finite Fourier expansion. -/
theorem referenceDensityTorusDensity_map_imaginaryUnit
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I id id)
      (referenceDensityTorusDensity L hL N ω x) =
      -referenceDensityTorusDensity L hL N ω x := by
  have hpair {n : ℕ} (i j : Fin n) :
      ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I id id) (pair i j) =
        -pair i j := by
    change ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I id id)
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector j)) =
      -(ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector j))
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap,
      LinearMap.smul_apply, gaussianGeneratorMap_black, gaussianGeneratorMap_white, id,
      map_smul, smul_mul_smul_comm, ← pow_two, Complex.I_sq, neg_one_smul]
  unfold referenceDensityTorusDensity referenceDensityTorusDensityFourier bilinearForm
  simp only [map_sum, map_smul, hpair, smul_neg, Finset.sum_neg_distrib]

end TiltedIsing.Impl.RG
