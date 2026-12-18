-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution

/-! # Gaussian splitting with the selected fields left external -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- Split the incoming covariance into the current shell and the next
covariance without integrating the selected fields. The field map `ψ`
acts only after the two noise blocks have been contracted
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedMoment_add_covariance {n d : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n) :
    finiteVolumeShellMoment (C₁ + C₂) LinearMap.id ψ X =
      finiteVolumeShellMoment C₂ LinearMap.id ψ
        (finiteVolumeShellMoment C₁ LinearMap.id LinearMap.id X) := by
  classical
  let U := GeneratorSpace n
  let V := GeneratorSpace d
  let a := firstStepGaussianAdditionIndexEquiv n ∘ Sum.inl
  let b := firstStepGaussianAdditionIndexEquiv n ∘ Sum.inr
  let C := firstStepGaussianAdditionDirectSumCovariance C₁ C₂
  let J : U →ₗ[ℂ] U × V := LinearMap.id.prod ψ
  let K : U →ₗ[ℂ] U × U := LinearMap.id.prod LinearMap.id
  let M : U →ₗ[ℂ] U × (U × V) := LinearMap.id.prod J
  have hC₁ : C.submatrix a a = C₁ := by
    ext i j
    simp [C, a, firstStepGaussianAdditionDirectSumCovariance]
  have hC₂ : C.submatrix b b = C₂ := by
    ext i j
    simp [C, b, firstStepGaussianAdditionDirectSumCovariance]
  have hab (i j : Fin n) : C (a i) (b j) = 0 := by
    simp [C, a, b, firstStepGaussianAdditionDirectSumCovariance]
  have hba (i j : Fin n) : C (b i) (a j) = 0 := by
    simp [C, a, b, firstStepGaussianAdditionDirectSumCovariance]
  have hM : (LinearMap.id.prodMap J).comp K = M := rfl
  have hfield : gaussianGeneratorMap a a + gaussianGeneratorMap b b =
      firstStepGaussianAdditionFieldMap n := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv n).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change (gaussianGeneratorMap a a + gaussianGeneratorMap b b) (blackVector i) =
        firstStepGaussianAdditionFieldMap n (blackVector i)
      rw [firstStepGaussianAdditionFieldMap, firstStepGaussianLinearGeneratorMap_black]
      simp [firstStepGaussianAdditionFieldCoefficient, a, b, Pi.single_apply, add_smul,
        Finset.sum_add_distrib]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change (gaussianGeneratorMap a a + gaussianGeneratorMap b b) (whiteVector i) =
        firstStepGaussianAdditionFieldMap n (whiteVector i)
      rw [firstStepGaussianAdditionFieldMap, firstStepGaussianLinearGeneratorMap_white]
      simp [firstStepGaussianAdditionFieldCoefficient, a, b, Pi.single_apply, add_smul,
        Finset.sum_add_distrib]
  have hmerge : (referenceUV_mergeGaussianBlocks (d := d) a b).comp M =
      (firstStepGaussianAdditionExternalFieldMap n d).comp J := by
    apply LinearMap.ext
    intro u
    simp only [referenceUV_mergeGaussianBlocks, firstStepGaussianAdditionExternalFieldMap,
      LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, LinearMap.id_apply, M, J]
    exact Prod.ext (LinearMap.congr_fun hfield u) rfl
  have hsplit := referenceUV_externalCovarianceFunctional_fubini C a b hab hba
    (ExteriorAlgebra.map M X)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmerge,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hC₁, hC₂] at hsplit
  rw [← firstStepGaussianAddition_external] at hsplit
  have hnat := referenceUV_gaussianWithSurvivors_map C₁ J (ExteriorAlgebra.map K X)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hM] at hnat
  change externalCovarianceFunctional (C₁ + C₂) (ExteriorAlgebra.map J X) =
    externalCovarianceFunctional C₂ (ExteriorAlgebra.map J (externalCovarianceFunctional C₁
      (ExteriorAlgebra.map K X)))
  change externalCovarianceFunctional (C₁ + C₂) (ExteriorAlgebra.map J X) =
    externalCovarianceFunctional C₂ (ExteriorAlgebra.map J (referenceUV_gaussianWithSurvivors C₁
      (ExteriorAlgebra.map K X)))
  rw [← hnat]
  exact hsplit

private theorem lastMode_selectedMoment_map_retained {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : Algebra n) :
    ExteriorAlgebra.map ψ (finiteVolumeShellMoment C LinearMap.id ξ X) =
      finiteVolumeShellMoment C LinearMap.id (ψ.comp ξ) X := by
  have h := referenceUV_gaussianWithSurvivors_map C ψ
    (ExteriorAlgebra.map (LinearMap.id.prod ξ) X)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
  exact h.symm

/-- Split the covariance and pass the outgoing scalar field change
through the terminal partial moment. The retained-variable map is
transported at the same time as the next covariance
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedMoment_add_covariance_rescale {n d : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n) :
    finiteVolumeShellMoment (C₁ + t ^ 2 • C₂) LinearMap.id (t • ψ) X =
      finiteVolumeShellMoment C₂ LinearMap.id ψ
        (finiteVolumeShellMoment C₁ LinearMap.id (t • LinearMap.id) X) := by
  let I : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let f := t • I
  have hid : gaussianGeneratorMap (id : Fin n → Fin n) id = I := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv n).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      exact gaussianGeneratorMap_black id id i
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      exact gaussianGeneratorMap_white id id i
  have hf : diracScalarGeneratorMap (n := n) t id id = f := by
    rw [diracScalarGeneratorMap, hid]
  have hmap : (diracJointGeneratorMap (n := n) (d := n) t id id).comp (I.prod I) =
      (I.prod I).comp f := by
    simp only [diracJointGeneratorMap, hf]
    rfl
  have hscale (Y : Algebra n) :
      finiteVolumeShellMoment C₂ I I (ExteriorAlgebra.map f Y) =
        ExteriorAlgebra.map f (finiteVolumeShellMoment (t ^ 2 • C₂) I I Y) := by
    have h := externalCovarianceFunctional_scalar_change (t ^ 2 • C₂) C₂ t rfl
      (ExteriorAlgebra.map (I.prod I) Y)
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hf] at h
    exact h
  have hψf : ψ.comp f = t • ψ := by
    ext x
    simp [f, I]
  let Y := finiteVolumeShellMoment C₁ I I X
  have hY : finiteVolumeShellMoment C₁ I f X = ExteriorAlgebra.map f Y :=
    (lastMode_selectedMoment_map_retained C₁ I f X).symm
  rw [lastMode_selectedMoment_add_covariance]
  change finiteVolumeShellMoment (t ^ 2 • C₂) I (t • ψ) Y =
    finiteVolumeShellMoment C₂ I ψ (finiteVolumeShellMoment C₁ I f X)
  have hret (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
      (W : Algebra n) :
      ExteriorAlgebra.map P (finiteVolumeShellMoment C I I W) =
        finiteVolumeShellMoment C I P W := by
    simpa only [I, LinearMap.comp_id] using lastMode_selectedMoment_map_retained C I P W
  rw [hY, ← hret C₂ ψ, hscale, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hret, hψf]

end TiltedIsing.Impl.Transfer
