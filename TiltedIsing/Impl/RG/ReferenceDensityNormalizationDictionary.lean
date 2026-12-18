-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShells
public import TiltedIsing.Impl.RG.TruncatedExpectationPolynomial
public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.Tactic

/-! # Fourier normalization of the continuum UV band

GMT20 (4.3), (4.6)–(4.11) and §2.1. The convolution
multiplier is the covariance in orthonormal mode coordinates.
The density matrices with coefficient (L^{-4}) instead use the
Fourier generators of (4.7). Their Gaussian covariance contains
(L^2) times the convolution multiplier.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Grassmann

/-- The UV band covariance on the Fourier generators of GMT20 (4.7),
in the `(h,N]` band The mode carrier can extend
beyond the integrated band and allows zero diagonal entries. -/
@[expose] noncomputable def referenceUV_bandCovariance (L : ℝ) (hL : 0 < L)
    (h N : ℤ) (M : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ :=
  Matrix.diagonal fun i =>
    let a := referenceDensityTorusDecode L hL M i
    (L : ℂ)^2 * (referenceDensityScalePropagator L N a.1 a.2.1 -
      referenceDensityScalePropagator L h a.1 a.2.1)

/-- The difference of cumulative multipliers is exactly the sum of the
shells above the lower endpoint, even for an empty band. -/
theorem referenceDensityTorusBandMultiplier_eq_sum (L : ℝ) (ω : Bool) (k : ℤ × ℤ)
    (h : ℤ) (n : ℕ) :
    referenceDensityScalePropagator L (h + (n : ℤ)) ω k -
        referenceDensityScalePropagator L h ω k =
      ∑ j ∈ Finset.range n, referenceDensityShellPropagator L (h + 1 + (j : ℤ)) ω k := by
  simp_rw [referenceDensityShellPropagator, referenceDensityScalePropagator]
  rw [← Finset.sum_div, ← sub_div]
  congr 1
  have hs := referenceDensityShellCutoff_sum_range L k (h + 1) n
  rw [show h + 1 + (n : ℤ) - 1 = h + (n : ℤ) by omega,
    show h + 1 - 1 = h by omega] at hs
  exact_mod_cast hs.symm

/-- The density expansion reads the same Fourier-generator band as the
spatial UV readout. -/
noncomputable abbrev referenceDensityTorusBandCovariance := referenceUV_bandCovariance

/-- Shell telescoping in the names used by the UV readout. -/
theorem referenceUV_bandMultiplier_eq_sum (L : ℝ) (ω : Bool) (k : ℤ × ℤ)
    (h : ℤ) (n : ℕ) :
    referenceDensityScalePropagator L (h + (n : ℤ)) ω k -
        referenceDensityScalePropagator L h ω k =
      ∑ j ∈ Finset.range n, referenceDensityShellPropagator L (h + 1 + (j : ℤ)) ω k :=
  referenceDensityTorusBandMultiplier_eq_sum L ω k h n

/-- On the common retained-mode carrier, a band with vanishing lower cutoff has exactly
the full finite reference covariance in Fourier-generator coordinates. -/
theorem referenceDensityTorusBandCovariance_eq_full_of_lowerCutoff_zero
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0) :
    referenceDensityTorusBandCovariance L hL h N N =
      referenceDensityTorusFullCovariance L hL N := by
  unfold referenceDensityTorusBandCovariance referenceUV_bandCovariance referenceDensityTorusFullCovariance
  congr 1
  funext i
  dsimp only [referenceDensityScalePropagator]
  rw [hIR (referenceDensityTorusDecode L hL N i).2.val, Complex.ofReal_zero, zero_div, sub_zero]
  simp only [referenceDensityScaleCutoff, referenceDensityPropagatorMultiplier,
    referenceDensityCutoffMultiplier, referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
    referenceDensityShellMomentum_eq_physicalModeMomentum, referenceDensityShellDispersion,
    referenceDensityTorusMomentum_eq_physicalModeMomentum, zpow_neg, zpow_natCast]

/-- The common-carrier band and full reference Gaussian agree as linear functionals when
the lower multiplier is zero. This covers arbitrary complete vertex insertions. -/
theorem referenceDensityTorusGaussianExpectation_eq_band_of_lowerCutoff_zero
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0) :
    gaussianCovarianceFunctional (referenceDensityTorusBandCovariance L hL h N N) =
      gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
        (referenceDensityTorusFullKernelDet_ne_zero L hL N) := by
  rw [referenceDensityTorusBandCovariance_eq_full_of_lowerCutoff_zero L hL N h hIR,
    ← referenceDensityTorusFullKernel_inv_transpose]
  exact gaussianCovarianceFunctional_eq_gaussianExpectation _ _

/-- The diagonal chiral contraction of a Fourier source in the Fourier-generator basis is
`L⁻²` times its Fourier coefficient: the covariance contributes `L²` and the density insertion
matrix contributes `L⁻⁴`. -/
theorem referenceDensityTorusSourceContraction_apply (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (aHat : (ℤ × ℤ) → ℂ)
    (i j : Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) :
    (referenceDensityTorusCovarianceMatrix L hL N ω *
      referenceDensityTorusMultiplicationMatrix L hL N aHat) i j =
      ((L : ℂ)^2)⁻¹ *
        referenceDensityPropagatorMultiplier L hL N ω (referenceDensityModeEnumeration L hL N i) *
        aHat ((referenceDensityModeEnumeration L hL N i).1 -
          (referenceDensityModeEnumeration L hL N j).1) := by
  classical
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [referenceDensityTorusCovarianceMatrix_eq_scaled_orthonormal,
    smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
    referenceDensityOrthonormalTorusCovarianceMatrix, Matrix.diagonal_mul,
    referenceDensityTorusMultiplicationMatrix]
  field_simp [hL']

/-- The orthonormal-mode contraction is not the Fourier-generator contraction when `L > 1`
and the constant source coefficient is nonzero. This is the diagnostic that detects the missing
`L²` factor in the original setup. -/
theorem referenceDensityTorusUnscaledSourceContraction_ne (L : ℝ) (hL : 0 < L) (hL₁ : 1 < L)
    (N : ℕ) (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) (ha : aHat 0 ≠ 0)
    (i : Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) :
    (referenceDensityOrthonormalTorusCovarianceMatrix L hL N ω *
      referenceDensityTorusMultiplicationMatrix L hL N aHat) i i ≠
    (referenceDensityTorusCovarianceMatrix L hL N ω *
      referenceDensityTorusMultiplicationMatrix L hL N aHat) i i := by
  classical
  let M := referenceDensityOrthonormalTorusCovarianceMatrix L hL N ω *
    referenceDensityTorusMultiplicationMatrix L hL N aHat
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : M i i ≠ 0 := by
    dsimp only [M]
    rw [referenceDensityOrthonormalTorusCovarianceMatrix, Matrix.diagonal_mul,
      referenceDensityTorusMultiplicationMatrix, sub_self]
    exact mul_ne_zero (referenceDensityPropagatorMultiplier_ne_zero L hL N ω _)
      (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hL')) ha)
  have hs : (L : ℂ)^2 ≠ 1 := by
    have hreal : L^2 ≠ 1 := by nlinarith
    exact_mod_cast hreal
  rw [referenceDensityTorusCovarianceMatrix_eq_scaled_orthonormal,
    smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
  intro heq
  have hmul : (1 - (L : ℂ) ^ 2) * M i i = 0 := by
    calc
      (1 - (L : ℂ) ^ 2) * M i i = M i i - (L : ℂ) ^ 2 * M i i := by ring
      _ = 0 := by simpa [M] using sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hmul with hfactor | hM
  · exact hs (sub_eq_zero.mp hfactor).symm
  · exact hm hM

/-- Reversing the black–white covariance sign gives one sign per density.
The two densities of every interaction leave only the external source sign.
This is the sign dictionary for the signed band convention in the anchored expansion. -/
theorem referenceDensityWickCoefficient_neg_covariance
    (m r : ℕ) (C : Matrix (Fin (m + 2 * r)) (Fin (m + 2 * r)) ℂ)
    (σ : Equiv.Perm (Fin (m + 2 * r))) :
    gaussianMomentCoefficient (-C) σ = (-1 : ℂ)^m * gaussianMomentCoefficient C σ := by
  have hsign : (-1 : ℂ)^(m + 2 * r) = (-1 : ℂ)^m := by
    rw [pow_add, pow_mul]
    norm_num
  unfold gaussianMomentCoefficient
  have hneg (i : Fin (m + 2 * r)) : (-C) (σ i) i = (-1 : ℂ) * C (σ i) i :=
    (Matrix.neg_apply _ _ _).trans (neg_eq_neg_one_mul _)
  simp only [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hsign]
  ring

/-- On the retained carrier, the signed band Wick factors of the anchored
expansion agree with the full-cutoff density Wick factors after the source
sign conversion. The 2r interaction currents contribute an even power of
the sign. -/
theorem referenceDensityTorusSignedBandWick_eq_full_of_lowerCutoff_zero
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (m r : ℕ)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (b w : Fin (m + 2 * r) → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (σ : Equiv.Perm (Fin (m + 2 * r))) :
    gaussianMomentCoefficient ((-referenceDensityTorusBandCovariance L hL h N N).submatrix b w) σ =
      (-1 : ℂ)^m * gaussianMomentCoefficient
        (((referenceDensityTorusFullKernel L hL N)⁻¹).transpose.submatrix b w) σ := by
  rw [referenceDensityTorusBandCovariance_eq_full_of_lowerCutoff_zero L hL N h hIR,
    referenceDensityTorusFullKernel_inv_transpose]
  have hneg : (-referenceDensityTorusFullCovariance L hL N).submatrix b w =
      -(referenceDensityTorusFullCovariance L hL N).submatrix b w := by
    ext i j
    rfl
  rw [hneg, referenceDensityWickCoefficient_neg_covariance]

end TiltedIsing.Impl.RG
