-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardOneDensity
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardEvaluation
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import Mathlib.Tactic

/-! # Exact modulation of scalar Gaussian moments

GMT20 (4.3), (4.9), (4.11). The opposite rescalings of the two
Grassmann colours cancel on every nonzero diagonal Wick pairing.
The same determinant argument works for a shell band with zero
diagonal entries.
-/

public section

open PowerSeries
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

private theorem grassmannPairScaling_comp_inverse {n : ℕ} (μ : Fin n → ℂ)
    (hμ : ∀ i, μ i ≠ 0) :
    (grassmannPairScaling μ).comp (grassmannPairScaling (fun i => (μ i)⁻¹)) =
      AlgHom.id ℂ (Algebra n) := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  have hB (i : Fin n) : (grassmannPairScaling μ)
      (grassmannPairScaling (fun i => (μ i)⁻¹) (psiB i)) = psiB i := by
    rw [grassmannPairScaling_psiB, map_smul, grassmannPairScaling_psiB,
      smul_smul, inv_mul_cancel₀ (hμ i), one_smul]
  have hW (i : Fin n) : (grassmannPairScaling μ)
      (grassmannPairScaling (fun i => (μ i)⁻¹) (psiW i)) = psiW i := by
    rw [grassmannPairScaling_psiW, map_smul, grassmannPairScaling_psiW,
      inv_inv, smul_smul, mul_inv_cancel₀ (hμ i), one_smul]
  by_cases h : j.val < n
  · let i : Fin n := ⟨j.val, h⟩
    have he : j = i.castLE (by omega) := Fin.ext rfl
    simpa only [he, Pi.basisFun_apply, blackVector, psiB, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply] using hB i
  · let i : Fin n := ⟨j.val - n, by omega⟩
    have he : j = ⟨n + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    simpa only [he, Pi.basisFun_apply, whiteVector, psiW, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply] using hW i

/-- The rescaling of the black generators by `μ` and the white generators by
`μ⁻¹` is an algebra automorphism when each weight is nonzero. -/
noncomputable def grassmannPairScalingEquiv {n : ℕ} (μ : Fin n → ℂ)
    (hμ : ∀ i, μ i ≠ 0) : Algebra n ≃ₐ[ℂ] Algebra n :=
  AlgEquiv.ofAlgHom (grassmannPairScaling μ) (grassmannPairScaling (fun i => (μ i)⁻¹))
    (grassmannPairScaling_comp_inverse μ hμ)
    (by simpa only [inv_inv] using (grassmannPairScaling_comp_inverse
      (fun i => (μ i)⁻¹) (fun i => inv_ne_zero (hμ i))))

/-- Diagonal Wick expectations on pair-homogeneous elements are preserved by the
momentum rescaling, including for singular covariances. -/
theorem gaussianCovarianceFunctional_pairScaling {n d : ℕ} (c μ : Fin n → ℂ)
    (hμ : ∀ i, μ i ≠ 0) {x : Algebra n} (hx : x ∈ pairHomogeneous n d) :
    gaussianCovarianceFunctional (Matrix.diagonal c) (grassmannPairScaling μ x) =
      gaussianCovarianceFunctional (Matrix.diagonal c) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, w, rfl⟩ := hx
    rw [grassmannPairScaling_pairWord, map_smul, gaussianCovarianceFunctional_pairWord, smul_eq_mul]
    have he : (Matrix.diagonal c).submatrix b w =
        (Matrix.of fun i j => Matrix.diagonal c (w j) (b i)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases h : b i = w j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [he]
    exact det_pairWord_diagonal_scaling c μ hμ b w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, map_smul]

/-- Each moment of the bare interaction is fixed by modulation. Multiplying these
moments by the bare coupling powers and inverse factorials gives the same partition
series with either sample. -/
theorem referenceDensityInteractionMoment_modulated_eq (L : ℝ) (hL : 0 < L) (N : ℕ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℂ)
    (σ : ℝ × ℝ) (vHat : ℤ × ℤ → ℂ) (r : ℕ) :
    gaussianCovarianceFunctional (Matrix.diagonal c)
        (referenceDensityTorusInteraction L hL N 1 (referenceDensityModulatedSample σ vHat) ^ r) =
      gaussianCovarianceFunctional (Matrix.diagonal c)
        (referenceDensityTorusInteraction L hL N 1 vHat ^ r) := by
  have h := gaussianCovarianceFunctional_pairScaling c
    (referenceDensityModulationWeight L hL N σ)
    (referenceDensityModulationWeight_ne_zero L hL N σ)
    (pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL N 1 vHat) r)
  rwa [map_pow, referenceDensityPairScaling_interaction] at h

/-- The zero-transfer density times an interaction power has the same expectation
with either sample. -/
theorem referenceDensityZeroTransferMoment_modulated_eq (L : ℝ) (hL : 0 < L) (N : ℕ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℂ)
    (σ : ℝ × ℝ) (vHat : ℤ × ℤ → ℂ) (ω : Bool) (r : ℕ) :
    gaussianCovarianceFunctional (Matrix.diagonal c)
        (referenceDensityTorusDensityFourier L hL N ω 0 *
          referenceDensityTorusInteraction L hL N 1 (referenceDensityModulatedSample σ vHat) ^ r) =
      gaussianCovarianceFunctional (Matrix.diagonal c)
        (referenceDensityTorusDensityFourier L hL N ω 0 *
          referenceDensityTorusInteraction L hL N 1 vHat ^ r) := by
  have h := gaussianCovarianceFunctional_pairScaling c
    (referenceDensityModulationWeight L hL N σ)
    (referenceDensityModulationWeight_ne_zero L hL N σ)
    (mul_mem_pairHomogeneous (referenceDensityTorusDensityFourier_mem L hL N ω 0)
      (pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL N 1 vHat) r))
  rw [map_mul, map_pow, referenceDensityPairScaling_interaction,
    referenceDensityPairScaling_densityFourier] at h
  simpa [referenceDensityModulationFactor, referenceDensityMomentumCharacter] using h

private theorem bandCovariance_modulationDiagonal (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h H : ℤ) :
    ∃ c, -referenceUV_bandCovariance L hL h H M = Matrix.diagonal c := by
  unfold referenceUV_bandCovariance
  exact ⟨_, Matrix.diagonal_neg _⟩

private theorem scalePropagator_reversal (L : ℝ) (h : ℤ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityScalePropagator L h ω (referenceDensityModeReversal k) =
      -referenceDensityScalePropagator L h ω k := by
  have hq : referenceDensityShellMomentum L (referenceDensityModeReversal k) =
      -referenceDensityShellMomentum L k := by
    simp only [referenceDensityShellMomentum_eq_physicalModeMomentum,
      referenceDensityPhysicalModeMomentum_reversal]
  unfold referenceDensityScalePropagator referenceDensityScaleCutoff
  rw [hq, smul_neg, honeycombShellCutoff_even]
  have hd : referenceDensityShellDispersion ω (-referenceDensityShellMomentum L k) =
      -referenceDensityShellDispersion ω (referenceDensityShellMomentum L k) := by
    unfold referenceDensityShellDispersion
    rw [← referenceDensityDiracDispersion_neg]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    ring
  rw [hd, div_neg]

private theorem bandGaussian_reversal (L : ℝ) (hL : 0 < L) (M : ℕ) (h H : ℤ)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h H M)
        (referenceDensityReversalMap L hL M F) =
      gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h H M) F := by
  let e := referenceDensityFieldReversal L hL M
  have hinj := (referenceDensityFieldReversal_involutive L hL M).injective
  apply diracParity_gaussian_reflection _ e
  intro i j
  unfold referenceUV_bandCovariance
  simp only [Matrix.neg_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    dsimp only [e]
    rw [referenceDensityTorusDecode_fieldReversal]
    simp only [referenceDensityRetainedReversal, scalePropagator_reversal]
    ring
  · rw [Matrix.diagonal_apply_ne _ (hinj.ne hij), Matrix.diagonal_apply_ne _ hij]
    simp

/-- The one-density insertion with a modulated even sample vanishes at every
finite band, at each order and every transfer. -/
theorem referenceUV_bandMoment_modulated_densityFourier_eq_zero (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h H : ℤ) (P : GMT20WardTorusParameters) (σ : ℝ × ℝ) (ω : Bool)
    (p : ℤ × ℤ) (r : ℕ) :
    gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h H M)
      (referenceDensityTorusDensityFourier L hL M ω p *
        referenceDensityTorusInteraction L hL M 1
          (referenceDensityModulatedSample σ (gmt20WardPotentialSample P L)) ^ r) = 0 := by
  let vHat := gmt20WardPotentialSample P L
  let wHat := referenceDensityModulatedSample σ vHat
  let E := gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h H M)
  let D := referenceDensityTorusDensityFourier L hL M ω p
  let I := referenceDensityTorusInteraction L hL M 1 wHat
  let V := referenceDensityTorusInteraction L hL M 1 vHat
  obtain ⟨c,hc⟩ := bandCovariance_modulationDiagonal L hL M h H
  have hE : E = gaussianCovarianceFunctional (Matrix.diagonal c) := by
    unfold E
    rw [hc]
  change E (D * I^r) = 0
  by_cases hp : p = 0
  · subst p
    have hs := referenceDensityZeroTransferMoment_modulated_eq L hL M c σ vHat ω r
    change gaussianCovarianceFunctional (Matrix.diagonal c) (D * I^r) =
      gaussianCovarianceFunctional (Matrix.diagonal c) (D * V^r) at hs
    rw [← hE] at hs
    rw [hs]
    have hrev := bandGaussian_reversal L hL M h H (D * V^r)
    rw [map_mul, map_pow] at hrev
    dsimp only [D, V, vHat] at hrev
    rw [referenceDensityReversalMap_densityFourier, referenceDensityReversalMap_interaction,
      neg_zero, neg_mul, map_neg] at hrev
    exact neg_eq_self.mp hrev
  · let t : ℝ × ℝ := (p.1, p.2)
    have hx := mul_mem_pairHomogeneous (referenceDensityTorusDensityFourier_mem L hL M ω p)
      (pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL M 1 wHat) r)
    have hs := gaussianCovarianceFunctional_pairScaling c
      (referenceDensityTranslationWeight L hL M t)
      (fun i => referenceDensityMomentumCharacter_ne_zero _ _) hx
    rw [map_mul, map_pow, referenceDensityTranslation_densityFourier,
      referenceDensityTranslation_interaction, smul_mul_assoc, map_smul, smul_eq_mul, ← hE] at hs
    have ht : referenceDensityMomentumCharacter t p ≠ 1 := by
      intro ht
      have hn := referenceDensityMomentumCharacter_norm t p
      rw [ht, norm_one, ← Real.exp_zero, Real.exp_eq_exp] at hn
      have h₁ : (p.1 : ℝ)^2 = 0 := by dsimp [t] at hn; nlinarith [sq_nonneg (p.2 : ℝ)]
      have h₂ : (p.2 : ℝ)^2 = 0 := by dsimp [t] at hn; nlinarith [sq_nonneg (p.1 : ℝ)]
      apply hp
      exact Prod.ext (by exact_mod_cast (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h₁)
        (by exact_mod_cast (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h₂)
    have hz : (referenceDensityMomentumCharacter t p - 1) * E (D * I^r) = 0 := by
      rw [sub_mul, one_mul]
      exact sub_eq_zero.mpr hs
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

/-- The scalar, zero-transfer one-density insertion of the modulated Ward model
vanishes at each interaction order. -/
theorem gmt20WardMoment_modulated_densityFourier_zero_eq_zero (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ) (ω : Bool) (r : ℕ) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)
        (referenceDensityTorusDensityFourier L hL N ω 0 *
          referenceDensityTorusInteraction L hL N 1
            (referenceDensityModulatedSample σ (gmt20WardPotentialSample P L)) ^ r) = 0 := by
  have he (x : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :=
    LinearMap.congr_fun (gaussianCovarianceFunctional_eq_gaussianExpectation _
      (gmt20WardGaussianKernel_det_ne_zero P L hL N)) x
  simp only [gaussianExpectationLinearMap_apply, gmt20WardGaussianKernel_inv_eq,
    Matrix.diagonal_transpose] at he
  rw [← he, referenceDensityZeroTransferMoment_modulated_eq, he]
  exact gmt20WardMoment_densityFourier_zero_eq_zero P L hL N ω r

/-- The finite Ward bare-coupling partition series is invariant under modulation.
The right-hand side is the Taylor series built from the modulated interaction. -/
theorem gmt20WardPartitionSeries_eq_modulated (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ) :
    gmt20WardPartitionSeries P L hL N =
      PowerSeries.mk (fun r => (r.factorial : ℂ)⁻¹ * ((P.wavefunction.val : ℂ)^2)^r *
        gaussianExpectation (gmt20WardGaussianKernel P L hL N)
          (gmt20WardGaussianKernel_det_ne_zero P L hL N)
          (referenceDensityTorusInteraction L hL N 1
            (referenceDensityModulatedSample σ (gmt20WardPotentialSample P L)) ^ r)) := by
  ext r
  unfold gmt20WardPartitionSeries
  rw [gmt20WardTwoSourceSeries_coeff, Finset.prod_empty, Subalgebra.coe_one, one_mul, coeff_mk]
  have he (x : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :=
    LinearMap.congr_fun (gaussianCovarianceFunctional_eq_gaussianExpectation _
      (gmt20WardGaussianKernel_det_ne_zero P L hL N)) x
  simp only [gaussianExpectationLinearMap_apply, gmt20WardGaussianKernel_inv_eq,
    Matrix.diagonal_transpose] at he
  simp only [← he, referenceDensityInteractionMoment_modulated_eq]

end TiltedIsing.Impl.RG
