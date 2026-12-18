-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGaussianPullback
import Mathlib.Tactic

/-! # Actual fast and slow Gaussian convolution

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. On arbitrary finite physical/output carriers, the
iterated normalized Berezin functional is the Gaussian with covariance
fast plus the actual two-sided slow contraction. This identity is on
the entire exterior algebra, before selecting an interaction insertion.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Independent fast/slow covariance, on a common finite carrier. -/
noncomputable def firstBulkIndependentCovariance {n d : ℕ}
    (C₀ : Matrix (Fin n) (Fin n) ℂ) (C₁ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (n+d)) (Fin (n+d)) ℂ :=
  Fin.addCases (fun i => Fin.addCases (C₀ i) (fun _ => 0))
    (fun i => Fin.addCases (fun _ => 0) (C₁ i))

/-- Actual physical field is fast plus the finite slow convolution. -/
noncomputable def firstBulkFastSlowMap {n d : ℕ}
    (B W : Fin n → Fin d → ℂ) :
    GeneratorSpace n →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d) :=
  LinearMap.id.prod (firstBulkColourLinearMap B W)

private theorem colourMap_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f g : GeneratorSpace n →ₗ[ℂ] M)
    (hb : ∀ i, f (blackVector i) = g (blackVector i))
    (hw : ∀ i, f (whiteVector i) = g (whiteVector i)) : f = g := by
  apply (Pi.basisFun ℂ (Fin (2*n))).ext
  intro j
  by_cases h : j.val < n
  · have he : (Pi.basisFun ℂ (Fin (2*n))) j = blackVector ⟨j.val,h⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he]
    exact hb _
  · have he : (Pi.basisFun ℂ (Fin (2*n))) j = whiteVector ⟨j.val-n,by omega⟩ := by
      rw [Pi.basisFun_apply]
      change Pi.single j 1 = Pi.single ⟨n+(j.val-n),by omega⟩ 1
      congr 1
      apply Fin.ext
      dsimp
      omega
    rw [he]
    exact hw _

private theorem jointMap_black {n d : ℕ} (i : Fin n) :
    firstBulkGaussianJointMap (Fin.castAdd d) (Fin.castAdd d) (Fin.natAdd n) (Fin.natAdd n)
      (blackVector i,0) = blackVector (Fin.castAdd d i) := by
  simp [firstBulkGaussianJointMap,gaussianGeneratorMap_black]

private theorem jointMap_white {n d : ℕ} (i : Fin n) :
    firstBulkGaussianJointMap (Fin.castAdd d) (Fin.castAdd d) (Fin.natAdd n) (Fin.natAdd n)
      (whiteVector i,0) = whiteVector (Fin.castAdd d i) := by
  simp [firstBulkGaussianJointMap,gaussianGeneratorMap_white]

private theorem jointMap_slow_black {n d : ℕ} (i : Fin d) :
    firstBulkGaussianJointMap (Fin.castAdd d) (Fin.castAdd d) (Fin.natAdd n) (Fin.natAdd n)
      (0,blackVector i) = blackVector (Fin.natAdd n i) := by
  simp [firstBulkGaussianJointMap,gaussianGeneratorMap_black]

private theorem jointMap_slow_white {n d : ℕ} (i : Fin d) :
    firstBulkGaussianJointMap (Fin.castAdd d) (Fin.castAdd d) (Fin.natAdd n) (Fin.natAdd n)
      (0,whiteVector i) = whiteVector (Fin.natAdd n i) := by
  simp [firstBulkGaussianJointMap,gaussianGeneratorMap_white]

private theorem fastSlowMap_joint {n d : ℕ} (B W : Fin n → Fin d → ℂ) :
    (firstBulkGaussianJointMap (Fin.castAdd d) (Fin.castAdd d) (Fin.natAdd n) (Fin.natAdd n)).comp
      (firstBulkFastSlowMap B W) =
      firstBulkColourLinearMap
        (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (B i))
        (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (W i)) := by
  apply colourMap_ext
  · intro i
    change gaussianGeneratorMap (Fin.castAdd d) (Fin.castAdd d) (blackVector i) +
      gaussianGeneratorMap (Fin.natAdd n) (Fin.natAdd n)
        (firstBulkColourLinearMap B W (blackVector i)) = _
    rw [firstBulkColourLinearMap_black,firstBulkColourLinearMap_black,
      gaussianGeneratorMap_black,map_sum,Fin.sum_univ_add]
    simp only [map_smul,gaussianGeneratorMap_black,Fin.addCases_left,Fin.addCases_right,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · intro i
    change gaussianGeneratorMap (Fin.castAdd d) (Fin.castAdd d) (whiteVector i) +
      gaussianGeneratorMap (Fin.natAdd n) (Fin.natAdd n)
        (firstBulkColourLinearMap B W (whiteVector i)) = _
    rw [firstBulkColourLinearMap_white,firstBulkColourLinearMap_white,
      gaussianGeneratorMap_white,map_sum,Fin.sum_univ_add]
    simp only [map_smul,gaussianGeneratorMap_white,Fin.addCases_left,Fin.addCases_right,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Integrating fast and slow fields reconstructs their covariance sum,
with the slow covariance pulled back by its two actual convolution
matrices. The insertion is arbitrary, not defined by this identity. -/
theorem firstBulkGaussian_fastSlow_convolution {n d : ℕ}
    (C₀ : Matrix (Fin n) (Fin n) ℂ) (C₁ : Matrix (Fin d) (Fin d) ℂ)
    (B W : Fin n → Fin d → ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional C₁
      (externalCovarianceFunctional C₀
        (ExteriorAlgebra.map (firstBulkFastSlowMap B W) F)) =
      gaussianCovarianceFunctional (C₀+firstBulkColourPullback C₁ B W) F := by
  let C := firstBulkIndependentCovariance C₀ C₁
  have hc₀ : C.submatrix (Fin.castAdd d) (Fin.castAdd d) = C₀ := by
    ext i j
    simp [C,firstBulkIndependentCovariance,Matrix.submatrix]
  have hc₁ : C.submatrix (Fin.natAdd n) (Fin.natAdd n) = C₁ := by
    ext i j
    simp [C,firstBulkIndependentCovariance,Matrix.submatrix]
  have h := firstBulkGaussian_fubini C (Fin.castAdd d) (Fin.castAdd d)
    (Fin.natAdd n) (Fin.natAdd n)
    (by intros; simp [C,firstBulkIndependentCovariance])
    (by intros; simp [C,firstBulkIndependentCovariance])
    (ExteriorAlgebra.map (firstBulkFastSlowMap B W) F)
  rw [hc₀,hc₁] at h
  rw [← h,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,fastSlowMap_joint]
  have hp := LinearMap.congr_fun (firstBulkColourFunctional_naturality C
    (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (B i))
    (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (W i))) F
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply] at hp
  rw [hp]
  have he : firstBulkColourPullback C
      (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (B i))
      (fun i => Fin.addCases (fun j => if j = i then 1 else 0) (W i)) =
      C₀+firstBulkColourPullback C₁ B W := by
    ext i j
    simp [firstBulkColourPullback,C,firstBulkIndependentCovariance,Fin.sum_univ_add,
      mul_add,Finset.sum_add_distrib]
  rw [he]

end TiltedIsing.Impl.RG
