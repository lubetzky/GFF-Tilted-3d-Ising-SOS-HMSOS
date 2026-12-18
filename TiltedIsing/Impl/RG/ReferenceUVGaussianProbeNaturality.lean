-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # Pullback of the logarithm to linear position probes

The colour-linear substitution acts only on the integrated fields.
The covariance pulls back bilinearly, with every external coefficient
retained. This applies when the same position or probe occurs more
than once.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries

/-- Colour-linear pullback of the actual external-valued Gaussian
functional, with the survivors fixed. -/
theorem referenceUV_externalCovarianceFunctional_linear
    {n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : Fin n → Fin m → ℂ) (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) X) =
      externalCovarianceFunctional
        (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) X := by
  let f := firstStepGaussianLinearGeneratorMap B W
  let g := f.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  have hL : g.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d)).comp f := by
    apply LinearMap.ext
    intro x
    ext <;> simp [g]
  have hR : g.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d) := by
    apply LinearMap.ext
    intro x
    ext <;> simp [g]
  change ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map g).toLinearMap) X = _
  apply DFunLike.congr_fun
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro Y ⟨r, s, t, b, w, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hL, hR]
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, externalCovarianceFunctional_separated,
    externalCovarianceFunctional_separated]
  exact congrArg (fun c : ℂ => c • ExteriorAlgebra.ιMulti ℂ t e)
    (LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C B W)
      (gaussianColourWord b w))

/-- The integral transform is compatible with all Gaussian cumulants,
so it is compatible with the complete labeled log. -/
theorem referenceUV_covarianceCumulant_linear
    {n m d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : Fin n → Fin m → ℂ) (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (X i)) =
      gaussianCovarianceJointCumulant
        (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) X := by
  let g := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
  let C' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
  change gaussianCovarianceJointCumulant C (g ∘ X) = gaussianCovarianceJointCumulant C' X
  have hm (S : Finset V) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (g ∘ X)).prod =
        externalCovarianceFunctional C' ((S.sort (· ≤ ·)).map X).prod := by
    rw [← List.map_map, ← map_list_prod]
    exact referenceUV_externalCovarianceFunctional_linear C B W _
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, hm]

/-- Substituting linear field probes in an insertion is exactly
substitution in its ordered generator word. -/
theorem GaussianOccurrenceFamily.insertion_map_linear
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) {M M' : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (f : M →ₗ[ℂ] M') (v : Fin N → M) (i : V) :
    ExteriorAlgebra.map f (a.insertion v i) = a.insertion (f ∘ v) i := by
  simp only [a.insertion_eq, ExteriorAlgebra.map_apply_ιMulti, Function.comp_assoc]

/-- The signed BBF formula for the full log with arbitrary colour-linear
integrated probes and arbitrary surviving probes. Its covariance entries
are the actual contracted probes, even when probe positions coincide. -/
theorem referenceUV_linearProbeLog_eq_markedTree
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin n) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (heven : ∀ i, Even (a.words i).length) (u : Finset (Fin (2 * d))) :
    let g := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let v := gaussianPhysicalSourceVectors b w e
    let X := a.insertion (g ∘ v)
    (monomialBasis d).coord u
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_finiteLog (Fintype.card V)
          (referenceUV_gaussianPartitionSeries C X (a.insertion_parityMap _ heven) - 1)) :
          Algebra.even d) : Algebra d) =
      gaussianMarkedTreeCoefficient a b w e
        (Matrix.of fun i j => ∑ x, ∑ y, B i x * C x y * W j y) u := by
  dsimp only
  rw [referenceUV_gaussianPartitionSeries_log_coeff]
  rw [show a.insertion
      (((firstStepGaussianLinearGeneratorMap B W).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) ∘
        gaussianPhysicalSourceVectors b w e) =
      (fun i => ExteriorAlgebra.map
        ((firstStepGaussianLinearGeneratorMap B W).prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
        (a.insertion (gaussianPhysicalSourceVectors b w e) i)) from
    funext fun i => (a.insertion_map_linear _ _ i).symm]
  rw [referenceUV_covarianceCumulant_linear, a.physical_tree_expansion b w e _ heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.RG
