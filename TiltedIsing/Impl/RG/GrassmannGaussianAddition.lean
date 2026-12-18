-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalNaturality
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! # Gaussian addition on a finite Grassmann algebra

The normalized Gaussian functional with covariance `C₁ + C₂` is the product Gaussian
functional on two independent copies, evaluated on the sum of their fields. The proof is a
finite Wick expansion: linearity reduces it to colour words, and the determinant expansion
under a linear field map gives exactly the sum of the two covariances. This is the finite
Gaussian addition identity used by the torus first-step convolution (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Reindex two copies using the left and right coordinate injections of `Fin (n+n)`. -/
@[expose] def firstStepGaussianAdditionIndexEquiv (n : ℕ) :
    Fin n ⊕ Fin n ≃ Fin (n + n) where
  toFun := Sum.elim (Fin.castAdd n) (fun i => i.addNat n)
  invFun := Fin.addCases Sum.inl Sum.inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.addCases]
    · change Fin.addCases Sum.inl Sum.inr (i.addNat n) = Sum.inr i
      simp [Fin.addCases, Fin.addNat]
  right_inv i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.addCases]
    · intro j
      apply Fin.ext
      simp [Fin.addCases, Fin.addNat]

/-- The covariance on two independent copies of one finite field space. -/
@[expose] noncomputable def firstStepGaussianAdditionDirectSumCovariance {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ := fun i j =>
  match (firstStepGaussianAdditionIndexEquiv n).symm i,
      (firstStepGaussianAdditionIndexEquiv n).symm j with
  | Sum.inl a, Sum.inl b => C₁ a b
  | Sum.inr a, Sum.inr b => C₂ a b
  | _, _ => 0

/-- The coefficient of the two-copy field sum `ψ₁ + ψ₂`. -/
@[expose] def firstStepGaussianAdditionFieldCoefficient (n : ℕ) :
    Fin n → Fin (n + n) → ℂ := fun i =>
  Pi.single (firstStepGaussianAdditionIndexEquiv n (Sum.inl i)) 1 +
    Pi.single (firstStepGaussianAdditionIndexEquiv n (Sum.inr i)) 1

/-- The colour-preserving Grassmann substitution which sends every physical field to the sum
of its two independent copies. -/
@[expose] noncomputable def firstStepGaussianAdditionFieldMap (n : ℕ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace (n + n) :=
  firstStepGaussianLinearGeneratorMap
    (firstStepGaussianAdditionFieldCoefficient n)
    (firstStepGaussianAdditionFieldCoefficient n)

/-- Pulling the block-diagonal covariance back along the field-sum map gives the sum covariance.
This is the coefficient identity behind finite Grassmann Gaussian addition. -/
theorem firstStepGaussianAddition_covariance {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.of (fun i j : Fin n =>
      ∑ a, ∑ b,
        firstStepGaussianAdditionFieldCoefficient n i a *
          firstStepGaussianAdditionDirectSumCovariance C₁ C₂ a b *
            firstStepGaussianAdditionFieldCoefficient n j b) = C₁ + C₂ := by
  classical
  ext i j
  simp_rw [← Equiv.sum_comp (firstStepGaussianAdditionIndexEquiv n)]
  simp [firstStepGaussianAdditionFieldCoefficient,
    firstStepGaussianAdditionDirectSumCovariance,
    Fintype.sum_sum_type, Finset.sum_add_distrib, mul_add, add_mul,
    Pi.single_apply]

/-- Finite Grassmann Gaussian addition for every polynomial. The functional on the right is
the iterated Gaussian integral over the two independent copies, written as the normalized
Berezin integral for their block-diagonal covariance after the substitution `ψ = ψ₁ + ψ₂`.
No covariance invertibility is required; the repository's doubled-kernel realization defines
both expectations at singular matrices. -/
theorem firstStepGaussianAddition {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional (C₁ + C₂) F =
      gaussianCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap n) F) := by
  have h := firstStepGaussianLinearFunctional_naturality
    (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
    (firstStepGaussianAdditionFieldCoefficient n)
    (firstStepGaussianAdditionFieldCoefficient n)
  have hcov := firstStepGaussianAddition_covariance C₁ C₂
  rw [hcov] at h
  exact LinearMap.congr_fun h F |>.symm

/-- Extend the Gaussian field-sum substitution to a joint algebra whose external Grassmann
generators are left untouched. This lets finite Gaussian addition act on nonsingular modes while
zero-symbol modes remain as unnormalized slow variables. -/
@[expose] noncomputable def firstStepGaussianAdditionExternalFieldMap (n d : ℕ) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace (n + n) × GeneratorSpace d) :=
  (firstStepGaussianAdditionFieldMap n).prodMap LinearMap.id

/-- Gaussian addition with arbitrary external Grassmann coefficients. The integrated fields are
replaced by sums of independent copies, while every external generator is fixed. -/
theorem firstStepGaussianAddition_external {n d : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (C₁ + C₂) F =
      externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F) := by
  have hin : (firstStepGaussianAdditionExternalFieldMap n d).comp
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inl ℂ (GeneratorSpace (n + n)) (GeneratorSpace d)).comp
        (firstStepGaussianAdditionFieldMap n) := by
    ext v <;> rfl
  have hout : (firstStepGaussianAdditionExternalFieldMap n d).comp
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inr ℂ (GeneratorSpace (n + n)) (GeneratorSpace d) := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · simp [firstStepGaussianAdditionExternalFieldMap]
    · rfl
  have map_inl (G : Algebra n) :
      ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d)
          (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) G) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace (n + n)) (GeneratorSpace d))
          (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap n) G) := by
    calc
      _ = ExteriorAlgebra.map
          ((firstStepGaussianAdditionExternalFieldMap n d).comp
            (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))) G := by
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      _ = ExteriorAlgebra.map
          ((LinearMap.inl ℂ (GeneratorSpace (n + n)) (GeneratorSpace d)).comp
            (firstStepGaussianAdditionFieldMap n)) G := by rw [hin]
      _ = _ := by rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have map_inr (A : Algebra d) :
      ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d)
          (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) A) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace (n + n)) (GeneratorSpace d)) A := by
    calc
      _ = ExteriorAlgebra.map
          ((firstStepGaussianAdditionExternalFieldMap n d).comp
            (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))) A := by
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      _ = _ := by rw [hout]
  have hword (r s t : ℕ) (b : Fin r → Fin n) (w : Fin s → Fin n)
      (e : Fin t → GeneratorSpace d) :
      ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d)
          (gaussianExternalWord b w e) =
        ExteriorAlgebra.map
            (LinearMap.inl ℂ (GeneratorSpace (n + n)) (GeneratorSpace d))
          (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap n)
            (gaussianColourWord b w)) *
          ExteriorAlgebra.map
            (LinearMap.inr ℂ (GeneratorSpace (n + n)) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ t e) := by
    unfold gaussianExternalWord
    rw [map_mul]
    rw [map_inl, map_inr]
  have hext : (externalCovarianceFunctional (d := d)
      (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)).comp
      (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d)).toLinearMap =
      externalCovarianceFunctional (d := d) (C₁ + C₂) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro F ⟨r, s, t, b, w, e, _, _, rfl⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hword,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_word]
    have hscalar := LinearMap.congr_fun
      (firstStepGaussianLinearFunctional_naturality
        (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (firstStepGaussianAdditionFieldCoefficient n)
        (firstStepGaussianAdditionFieldCoefficient n))
      (gaussianColourWord b w)
    rw [firstStepGaussianAddition_covariance] at hscalar
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hscalar
    rw [hscalar.symm]
    simp [firstStepGaussianAdditionFieldMap]
  exact (LinearMap.congr_fun hext F).symm

/-- The unnormalized free Gaussian integral, extended coefficientwise to a retained external
Grassmann algebra. Its value is the true Berezin integral with quadratic kernel `K` applied to
the integrated factor; the external generators are not integrated. -/
@[expose] noncomputable def firstStepExternalUnnormalizedGaussian
    {n d : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    GaussianExternalAlgebra n d →ₗ[ℂ] Algebra d :=
  (TensorProduct.lid ℂ (Algebra d)).toLinearMap.comp
    ((TensorProduct.map
      ((berezin n).comp (LinearMap.mulRight ℂ (bilinearExp n K)))
      (LinearMap.id : Algebra d →ₗ[ℂ] Algebra d)).comp
      ((GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
        (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace d))).symm.toLinearMap.comp
          (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n)
            (GeneratorSpace d)).toLinearMap))

/-- The unnormalized external Gaussian functional acts on a separated product by the actual
Berezin integral of its integrated factor. -/
theorem firstStepExternalUnnormalizedGaussian_separated {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) (A : Algebra d) :
    firstStepExternalUnnormalizedGaussian K
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) A) =
      berezin n (F * bilinearExp n K) • A := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [firstStepExternalUnnormalizedGaussian]

/-- On a nonsingular free kernel, the external unnormalized Berezin functional is its free
determinant times the normalized Gaussian functional. -/
theorem firstStepExternalUnnormalizedGaussian_eq {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    firstStepExternalUnnormalizedGaussian (d := d) K =
      K.det • externalCovarianceFunctional (d := d) (K⁻¹.transpose) := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r, s, t, b, w, e, _, _, rfl⟩
  change firstStepExternalUnnormalizedGaussian (d := d) K
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
          (gaussianColourWord b w) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ t e)) = _
  rw [firstStepExternalUnnormalizedGaussian_separated]
  simp only [LinearMap.smul_apply]
  rw [externalCovarianceFunctional_word,
    gaussianCovarianceFunctional_eq_gaussianExpectation K hK]
  simp only [gaussianExpectationLinearMap_apply]
  rw [berezin_rewriting K hK]
  simp [smul_smul]

/-- Unnormalized Gaussian addition, with the free normalization retained and arbitrary external
Grassmann coefficients left available for a later slow Berezin integral. This is the finite
normalizer bridge used when singular zero modes remain in the slow carrier. -/
theorem firstStepGaussianAddition_external_unnormalized {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ)
    (hC : C₁ + C₂ = K⁻¹.transpose)
    (F : GaussianExternalAlgebra n d) :
    firstStepExternalUnnormalizedGaussian (d := d) K F =
      K.det • externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F) := by
  rw [firstStepExternalUnnormalizedGaussian_eq K hK]
  calc
    K.det • externalCovarianceFunctional (d := d) (K⁻¹.transpose) F =
        K.det • externalCovarianceFunctional (d := d) (C₁ + C₂) F := by rw [← hC]
    _ = _ := by rw [firstStepGaussianAddition_external]

/-! ## External unnormalized Gaussian addition

Lean statement (verbatim):

```lean
theorem firstStepGaussianAddition_external_unnormalized {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ)
    (hC : C₁ + C₂ = K⁻¹.transpose)
    (F : GaussianExternalAlgebra n d) :
    firstStepExternalUnnormalizedGaussian K F =
      K.det • externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F)
```

- Free Gaussian kernel: `K` and `hK` are the source's nonsingular modes and their exact
  determinant well-definedness condition.
- Covariance split: `C₁`, `C₂`, and `hC` state the addition identity for the total covariance
  `K⁻¹.transpose`; no extra premise is added to a source theorem.
- Retained coefficients: `F` is arbitrary in the joint integrated/external Grassmann algebra;
  the field map fixes the external factor for later slow integration.
- Conclusion: the original unnormalized Gaussian integral is the free determinant times the
  normalized convolution, with its unnormalized factor retained explicitly.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ## Gaussian addition with external Grassmann coefficients

Lean statement (verbatim):

```lean
theorem firstStepGaussianAddition_external {n d : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (C₁ + C₂) F =
      externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F)
```

- Integrated covariances: `C₁` and `C₂` are arbitrary, including singular covariances.
- Joint polynomial: `F` includes arbitrary integrated and external Grassmann generators.
- External generators: `firstStepGaussianAdditionExternalFieldMap` fixes the external factor and
  sends each integrated field to the sum of its independent copies.
- Conclusion: normalized Gaussian addition holds coefficientwise in the external algebra, so
  retained slow generators are not integrated or divided out.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ## Finite Gaussian addition

Lean statement (verbatim):

```lean
theorem firstStepGaussianAddition {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional (C₁ + C₂) F =
      gaussianCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
        (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap n) F)
```

- Covariances: `C₁` and `C₂` are arbitrary finite Grassmann covariances, including singular
  ones; no inverse or determinant premise is added.
- Polynomial: `F` is universally quantified in the source space `Algebra n`.
- Field addition: `firstStepGaussianAdditionFieldMap` sends both black and white generators to
  the sum of their corresponding independent copies.
- Iterated integral: the block-diagonal direct-sum covariance represents two independent
  Gaussian integrations; its evaluation after the field-sum substitution is the finite
  iterated Berezin integral.
- Conclusion: the covariance of the sum is exactly `C₁ + C₂` on the full exterior algebra.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
