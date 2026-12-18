-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini
public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceShellFlow
public import TiltedIsing.Impl.RG.ReferenceUVTorusPartitionDerivatives
import Mathlib.Tactic

/-! # The torus formal log on a common carrier

Use the same finite torus Fourier carrier before and after a
shell step. The integrated covariance changes with the band, but the
insertion polynomials and all formal source labels stay fixed.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem fieldSum_eq_add_blocks (n : ℕ) :
    firstStepGaussianAdditionFieldMap n =
      gaussianGeneratorMap (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inl)
        (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inl) +
      gaussianGeneratorMap (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inr)
        (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inr) := by
  classical
  apply (Pi.basisFun ℂ (Fin (2*n))).ext
  intro i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have hj : (Pi.basisFun ℂ (Fin (2*n))) i = blackVector j := by
      rw [Pi.basisFun_apply]
      rfl
    rw [hj]
    simp [firstStepGaussianAdditionFieldMap, firstStepGaussianAdditionFieldCoefficient,
      Finset.sum_add_distrib, Pi.single_apply, add_smul]
  · let j : Fin n := ⟨i.val - n, by omega⟩
    have hj : (Pi.basisFun ℂ (Fin (2*n))) i = whiteVector j := by
      rw [Pi.basisFun_apply]
      unfold whiteVector
      congr 1
      apply Fin.ext
      dsimp [j]
      omega
    rw [hj]
    simp [firstStepGaussianAdditionFieldMap, firstStepGaussianAdditionFieldCoefficient,
      Finset.sum_add_distrib, Pi.single_apply, add_smul]

private theorem substitution_merge {n d : ℕ} (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (F : Algebra n) :
    ExteriorAlgebra.map
        (referenceUV_mergeGaussianBlocks
          (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inl)
          (firstStepGaussianAdditionIndexEquiv n ∘ Sum.inr))
      (ExteriorAlgebra.map
        (LinearMap.id.prodMap
          (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
            (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P))
        (referenceUV_externalSubstitution LinearMap.id F)) =
    ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d)
      (referenceUV_externalSubstitution P F) := by
  simp only [referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  apply LinearMap.ext
  intro v
  simp [referenceUV_mergeGaussianBlocks, firstStepGaussianAdditionExternalFieldMap,
    fieldSum_eq_add_blocks]

/-- Splitting a normalized covariance sum into two successive
integrations keeps the same surviving probes as the direct integral. -/
theorem referenceUV_externalSubstitution_integrate_add {n d : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (F : Algebra n) :
    externalCovarianceFunctional (C₁ + C₂) (referenceUV_externalSubstitution P F) =
      externalCovarianceFunctional C₂ (referenceUV_externalSubstitution P
        (externalCovarianceFunctional C₁ (referenceUV_externalSubstitution LinearMap.id F))) := by
  let b := firstStepGaussianAdditionIndexEquiv n ∘ Sum.inl
  let c := firstStepGaussianAdditionIndexEquiv n ∘ Sum.inr
  let C := firstStepGaussianAdditionDirectSumCovariance C₁ C₂
  let P' := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
    (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P
  let X := referenceUV_externalSubstitution LinearMap.id F
  have hb : C.submatrix b b = C₁ := by
    ext i j
    simp [C, b, firstStepGaussianAdditionDirectSumCovariance, Matrix.submatrix_apply]
  have hc : C.submatrix c c = C₂ := by
    ext i j
    simp [C, c, firstStepGaussianAdditionDirectSumCovariance, Matrix.submatrix_apply]
  rw [firstStepGaussianAddition_external, ← substitution_merge P F]
  change externalCovarianceFunctional C (ExteriorAlgebra.map (referenceUV_mergeGaussianBlocks b c)
    (ExteriorAlgebra.map (LinearMap.id.prodMap P') X)) = _
  rw [referenceUV_externalCovarianceFunctional_fubini C b c
    (fun i j => by simp [C, b, c, firstStepGaussianAdditionDirectSumCovariance])
    (fun i j => by simp [C, b, c, firstStepGaussianAdditionDirectSumCovariance]),
    hb, hc, referenceUV_gaussianWithSurvivors_map]
  rfl

/-- The actual formal torus partition coefficients compose by integrating
the band `(k,N]` and then the shell band `(h,k]`, on the same Fourier carrier. -/
theorem referenceUV_torusPartitionSeries_split_commonCarrier
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    referenceUV_multivariateSeriesMap (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom
        (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven) =
      referenceUV_torusPartitionSeries L hL h N M P X heven := by
  apply MvPowerSeries.ext
  intro a
  apply Subtype.ext
  let F := ((a.support.sort (· ≤ ·)).map (fun i =>
    ((a i).factorial : ℂ)⁻¹ • (X i)^(a i))).prod
  have hF {p : ℕ}
      (Q : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
        GeneratorSpace p) :
      referenceUV_externalSubstitution Q F =
        ((a.support.sort (· ≤ ·)).map (fun i => ((a i).factorial : ℂ)⁻¹ •
          referenceUV_externalSubstitution Q (X i)^(a i))).prod := by
    unfold F
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, map_smul, map_pow]
  change externalCovarianceFunctional (-referenceUV_bandCovariance L hL h k M)
    (referenceUV_externalSubstitution P (externalCovarianceFunctional
      (-referenceUV_bandCovariance L hL k N M) _)) =
    externalCovarianceFunctional (-referenceUV_bandCovariance L hL h N M) _
  rw [← hF LinearMap.id, ← hF P, referenceUV_bandCovariance_split L hL h k N M, add_comm]
  exact (referenceUV_externalSubstitution_integrate_add _ _ P F).symm

/-- On the common finite carrier the next shell map of the intermediate
formal log is the direct formal log, at every coupling and source order. -/
theorem referenceUV_torusFormalLog_shellStep_commonCarrier
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    referenceUV_formalSourceShellStep
      (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom
        (referenceUV_formalSourceLog
          (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)) =
      referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven) := by
  unfold referenceUV_formalSourceShellStep
  rw [referenceUV_formalSourceExp_formalSourceLog
      (referenceUV_torusPartitionSeries_constantCoeff L hL k N M LinearMap.id X heven),
    referenceUV_torusPartitionSeries_split_commonCarrier]

end TiltedIsing.Impl.RG
