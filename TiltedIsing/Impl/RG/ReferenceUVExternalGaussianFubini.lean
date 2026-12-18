-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBandComposition
import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFunctional
import Mathlib.Tactic

/-! # Independent Gaussian blocks with surviving probes

Fast and shell integrations act on separate copies of
the same finite mode space. The surviving test generators are left
available in both orders of integration.
-/

public section

open scoped BigOperators TensorProduct

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Merge the two integrated mode blocks and preserve the external probes. -/
@[expose] noncomputable def referenceUV_mergeGaussianBlocks {N n m d : ℕ}
    (b : Fin n → Fin N) (c : Fin m → Fin N) :
    (GeneratorSpace n × (GeneratorSpace m × GeneratorSpace d)) →ₗ[ℂ]
      (GeneratorSpace N × GeneratorSpace d) :=
  ((LinearMap.inl ℂ (GeneratorSpace N) (GeneratorSpace d)).comp (gaussianGeneratorMap b b)).coprod
    (((LinearMap.inl ℂ (GeneratorSpace N) (GeneratorSpace d)).comp (gaussianGeneratorMap c c)).coprod
      (LinearMap.inr ℂ (GeneratorSpace N) (GeneratorSpace d)))

/-- Gaussian integration with an arbitrary module of surviving generators.
For a finite coordinate module this is the existing external Gaussian functional. -/
@[expose] noncomputable def referenceUV_gaussianWithSurvivors {n : ℕ}
    {S : Type*} [AddCommGroup S] [Module ℂ S] (C : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra ℂ (GeneratorSpace n × S) →ₗ[ℂ] ExteriorAlgebra ℂ S :=
  (TensorProduct.lid ℂ (ExteriorAlgebra ℂ S)).toLinearMap.comp
    ((TensorProduct.map (gaussianCovarianceFunctional C) LinearMap.id).comp
      ((GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
        (fun i : ℕ => ⋀[ℂ]^i S)).symm.toLinearMap.comp
          (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n) S).toLinearMap))

private theorem gaussianWithSurvivors_separated {n : ℕ}
    {S : Type*} [AddCommGroup S] [Module ℂ S] (C : Matrix (Fin n) (Fin n) ℂ)
    (F : Algebra n) (A : ExteriorAlgebra ℂ S) :
    referenceUV_gaussianWithSurvivors C
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) S) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) S) A) =
      gaussianCovarianceFunctional C F • A := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [referenceUV_gaussianWithSurvivors]

private theorem exterior_ext_separated {M S T : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T]
    (f g : ExteriorAlgebra ℂ (M × S) →ₗ[ℂ] T)
    (h : ∀ (F : ExteriorAlgebra ℂ M) (A : ExteriorAlgebra ℂ S),
      f (ExteriorAlgebra.map (LinearMap.inl ℂ M S) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ M S) A) =
      g (ExteriorAlgebra.map (LinearMap.inl ℂ M S) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ M S) A)) :
    f = g := by
  let E := ExteriorAlgebra.prodEquivTensor ℂ M S
  let I := (GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i M)
    (fun i : ℕ => ⋀[ℂ]^i S))
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (I.trans E.symm.toLinearEquiv).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    change f ((ExteriorAlgebra.prodEquivTensor ℂ M S).symm (a ᵍ⊗ₜ[ℂ] b)) =
      g ((ExteriorAlgebra.prodEquivTensor ℂ M S).symm (a ᵍ⊗ₜ[ℂ] b))
    rw [ExteriorAlgebra.prodEquivTensor_symm_tmul]
    exact h a b
  | add p q hp hq => simp only [map_add, hp, hq]

/-- A linear substitution on the surviving generators commutes with
integrating a disjoint Gaussian block. -/
theorem referenceUV_gaussianWithSurvivors_map {n : ℕ} {S T : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (C : Matrix (Fin n) (Fin n) ℂ) (P : S →ₗ[ℂ] T)
    (F : ExteriorAlgebra ℂ (GeneratorSpace n × S)) :
    referenceUV_gaussianWithSurvivors C
      (ExteriorAlgebra.map (LinearMap.id.prodMap P) F) =
      ExteriorAlgebra.map P (referenceUV_gaussianWithSurvivors C F) := by
  let G : (GeneratorSpace n × S) →ₗ[ℂ] (GeneratorSpace n × T) := LinearMap.id.prodMap P
  have hl : G.comp (LinearMap.inl ℂ (GeneratorSpace n) S) =
      LinearMap.inl ℂ (GeneratorSpace n) T := by
    apply LinearMap.ext
    intro x
    simp [G]
  have hr : G.comp (LinearMap.inr ℂ (GeneratorSpace n) S) =
      (LinearMap.inr ℂ (GeneratorSpace n) T).comp P := by
    apply LinearMap.ext
    intro x
    simp [G]
  change ((referenceUV_gaussianWithSurvivors C).comp (ExteriorAlgebra.map G).toLinearMap) F =
    ((ExteriorAlgebra.map P).toLinearMap.comp (referenceUV_gaussianWithSurvivors C)) F
  apply DFunLike.congr_fun
  apply exterior_ext_separated
  intro A B
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, hl, hr]
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, gaussianWithSurvivors_separated,
    gaussianWithSurvivors_separated, map_smul]

/-- Integrating independent fast and shell blocks agrees with successive
integration, with a third space of surviving generators kept throughout. -/
theorem referenceUV_externalCovarianceFunctional_fubini {N n m d : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (b : Fin n → Fin N) (c : Fin m → Fin N)
    (hbc : ∀ i j, C (b i) (c j) = 0) (hcb : ∀ i j, C (c i) (b j) = 0)
    (F : ExteriorAlgebra ℂ (GeneratorSpace n × (GeneratorSpace m × GeneratorSpace d))) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (referenceUV_mergeGaussianBlocks b c) F) =
      externalCovarianceFunctional (C.submatrix c c)
        (referenceUV_gaussianWithSurvivors (C.submatrix b b) F) := by
  let U := GeneratorSpace n
  let V := GeneratorSpace m
  let W := GeneratorSpace d
  let H := GeneratorSpace N
  let l : U →ₗ[ℂ] H × W := (LinearMap.inl ℂ H W).comp (gaussianGeneratorMap b b)
  let r : (V × W) →ₗ[ℂ] H × W :=
    ((LinearMap.inl ℂ H W).comp (gaussianGeneratorMap c c)).coprod (LinearMap.inr ℂ H W)
  let E := externalCovarianceFunctional (d := d) C
  let E₁ := referenceUV_gaussianWithSurvivors (S := V × W) (C.submatrix b b)
  let E₂ := externalCovarianceFunctional (d := d) (C.submatrix c c)
  have he : E.comp (ExteriorAlgebra.map (l.coprod r)).toLinearMap = E₂.comp E₁ := by
    apply exterior_ext_separated
    intro A B
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, LinearMap.coprod_inl, LinearMap.coprod_inr]
    change E (ExteriorAlgebra.map l A * ExteriorAlgebra.map r B) =
      E₂ (E₁ (ExteriorAlgebra.map (LinearMap.inl ℂ U (V × W)) A *
        ExteriorAlgebra.map (LinearMap.inr ℂ U (V × W)) B))
    rw [show E₁ = referenceUV_gaussianWithSurvivors (C.submatrix b b) from rfl,
      gaussianWithSurvivors_separated, map_smul]
    let lhs := (E.comp (LinearMap.mulLeft ℂ (ExteriorAlgebra.map l A))).comp
      (ExteriorAlgebra.map r).toLinearMap
    let rhs := gaussianCovarianceFunctional (C.submatrix b b) A • E₂
    change lhs B = rhs B
    apply DFunLike.congr_fun
    apply exterior_ext_separated
    intro D G
    have hr₁ : r.comp (LinearMap.inl ℂ V W) =
        (LinearMap.inl ℂ H W).comp (gaussianGeneratorMap c c) := LinearMap.coprod_inl _ _
    have hr₂ : r.comp (LinearMap.inr ℂ V W) = LinearMap.inr ℂ H W := LinearMap.coprod_inr _ _
    simp only [lhs, rhs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      hr₁, hr₂]
    simp only [l, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, ← mul_assoc,
      ← map_mul]
    change E (_ * _) = _ • E₂ (_ * _)
    rw [show E = externalCovarianceFunctional C from rfl,
      show E₂ = externalCovarianceFunctional (C.submatrix c c) from rfl,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated,
      gaussianCovarianceFunctional_independent C b b c c hbc hcb, mul_smul]
  exact DFunLike.congr_fun he F

end TiltedIsing.Impl.RG
