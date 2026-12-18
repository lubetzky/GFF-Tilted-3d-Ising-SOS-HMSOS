-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShells
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import Mathlib.Tactic

/-!
# Fourier normalization of the ultraviolet band on a general period lattice

The transfer of `ReferenceDensityNormalizationDictionary.lean` (GMT20 (4.3), (4.6)–(4.11)) to the
generic carrier and to the lattice model on `ℝ²/Bℤ²`. The band covariance on
the Fourier generators is `|Λ|(G_{≤N} - G_{≤h})` with `|Λ|` the torus area (`|det B|` on the
lattice, `L²` on the square); it is a diagonal carrier covariance
(`referenceLatticeCarrierDiagonalCovariance`), so the square band covariance is the carrier object
at `referenceLatticeSquareDatum` by `rfl` and the lattice one at `B = L • 1` is the square one
(`referenceLatticeTorusBandCovariance_smul_one_eq`). The source contraction
`(C_ω A)_{ij} = |Λ|⁻¹ m_ω(k_i) Â(k_i - k_j)` holds on every carrier
(`referenceLatticeCarrierSourceContraction_apply`), as does the diagnostic that the orthonormal
contraction differs from it when `|Λ| ≠ 1`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-! ### Carrier-level objects -/

/-- A diagonal Fourier-generator covariance `|Λ| m_ω(k)` on the two-chirality carrier. -/
noncomputable def referenceLatticeCarrierDiagonalCovariance (D : ReferenceLatticeCarrierDatum)
    (m : Bool → (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  Matrix.diagonal fun i =>
    D.volume * m (referenceLatticeCarrierDecode D i).1 (referenceLatticeCarrierDecode D i).2.1

/-- **The source contraction on any carrier.** The covariance contributes `|Λ|` and the density
matrix `|Λ|⁻²`, so `(C_ω A)_{ij} = |Λ|⁻¹ m_ω(k_i) Â(k_i - k_j)`. -/
theorem referenceLatticeCarrierSourceContraction_apply (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) (i j : Fin (Fintype.card (ReferenceLatticeCarrierMode D))) :
    (referenceLatticeCarrierCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D aHat) i j =
      D.volume⁻¹ * D.multiplier ω (referenceLatticeCarrierEnumeration D i) *
        aHat ((referenceLatticeCarrierEnumeration D i).1 -
          (referenceLatticeCarrierEnumeration D j).1) := by
  have hv := D.volume_ne_zero
  rw [referenceLatticeCarrierCovarianceMatrix, Matrix.diagonal_mul,
    referenceLatticeCarrierMultiplicationMatrix, D.densityNorm_eq]
  field_simp

/-- **The normalization diagnostic on any carrier.** If `|Λ| ≠ 1` and `Â(0) ≠ 0`, the
orthonormal-mode contraction is not the Fourier-generator contraction. -/
theorem referenceLatticeCarrierUnscaledSourceContraction_ne (D : ReferenceLatticeCarrierDatum)
    (hD : D.volume ≠ 1) (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) (ha : aHat 0 ≠ 0)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierMode D))) :
    (referenceLatticeCarrierOrthonormalCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D aHat) i i ≠
    (referenceLatticeCarrierCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D aHat) i i := by
  have hv := D.volume_ne_zero
  have hm : (referenceLatticeCarrierOrthonormalCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D aHat) i i ≠ 0 := by
    rw [referenceLatticeCarrierOrthonormalCovarianceMatrix, Matrix.diagonal_mul,
      referenceLatticeCarrierMultiplicationMatrix, sub_self, D.densityNorm_eq]
    exact mul_ne_zero (D.multiplier_ne_zero ω _)
      (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hv)) ha)
  rw [referenceLatticeCarrierCovarianceMatrix_eq_scaled_orthonormal, smul_mul_assoc,
    Matrix.smul_apply, smul_eq_mul]
  intro h
  apply hD
  have h' : (D.volume - 1) * (referenceLatticeCarrierOrthonormalCovarianceMatrix D ω *
      referenceLatticeCarrierMultiplicationMatrix D aHat) i i = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hm)

/-! ### The band covariance on `ℝ²/Bℤ²` -/

/-- Shell telescoping of the cumulative multipliers, for any momentum map and profile. -/
theorem referenceLatticeBandMultiplier_eq_sum (χ : ReferenceLatticeProfile)
    (q : ℤ × ℤ → ℝ × ℝ) (ω : Bool) (k : ℤ × ℤ) (h : ℤ) (n : ℕ) :
    referenceLatticeScalePropagator χ q (h + (n : ℤ)) ω k -
        referenceLatticeScalePropagator χ q h ω k =
      ∑ j ∈ Finset.range n, referenceLatticeShellPropagator χ q (h + 1 + (j : ℤ)) ω k := by
  simp_rw [referenceLatticeShellPropagator, referenceLatticeScalePropagator]
  rw [← Finset.sum_div, ← sub_div]
  congr 1
  have hs := referenceLatticeShellCutoff_sum_range χ q k (h + 1) n
  rw [show h + 1 + (n : ℤ) - 1 = h + (n : ℤ) by omega,
    show h + 1 - 1 = h by omega] at hs
  exact_mod_cast hs.symm

/-- The ultraviolet band covariance `|det B|(G_{≤N} - G_{≤h})` on the Fourier generators of the
lattice model at ultraviolet index `M`. -/
noncomputable def referenceLatticeTorusBandCovariance (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (h N : ℤ) (M : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB M)))
      (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB M))) ℂ :=
  referenceLatticeCarrierDiagonalCovariance (referenceLatticeDatum χ B hB M)
    (fun ω k => referenceLatticeTorusScalePropagator χ B N ω k -
      referenceLatticeTorusScalePropagator χ B h ω k)

/-- The cumulative scale propagator at the ultraviolet index is the propagator multiplier. -/
theorem referenceLatticeTorusScalePropagator_natCast (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (k : ReferenceLatticeRetainedMode χ B hB N) :
    referenceLatticeTorusScalePropagator χ B (N : ℤ) ω k.1 =
      referenceLatticePropagatorMultiplier χ B hB N ω k := by
  simp only [referenceLatticeTorusScalePropagator, referenceLatticeScalePropagator,
    referenceLatticeScaleCutoff, referenceLatticePropagatorMultiplier,
    referenceLatticeCutoffMultiplier, referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
    referenceDensityShellDispersion, referenceLatticeTorusMomentum, zpow_neg, zpow_natCast]

/-- A band with vanishing lower cutoff is the full finite covariance. -/
theorem referenceLatticeTorusBandCovariance_eq_full_of_lowerCutoff_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (h : ℤ)
    (hIR : ∀ k, referenceLatticeTorusScaleCutoff χ B h k = 0) :
    referenceLatticeTorusBandCovariance χ B hB h N N =
      referenceLatticeTorusFullCovariance χ B hB N := by
  unfold referenceLatticeTorusBandCovariance referenceLatticeCarrierDiagonalCovariance
    referenceLatticeTorusFullCovariance referenceLatticeCarrierFullCovariance
  congr 1
  funext i
  congr 1
  have hlow : referenceLatticeTorusScalePropagator χ B h
      (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).1
      (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).2.1 = 0 := by
    simp only [referenceLatticeTorusScalePropagator, referenceLatticeScalePropagator]
    rw [show referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) h _ = 0 from hIR _,
      Complex.ofReal_zero, zero_div]
  dsimp only
  rw [hlow, sub_zero]
  exact referenceLatticeTorusScalePropagator_natCast χ B hB N _ _

/-- With vanishing lower cutoff, the band and full reference Gaussians agree as functionals. -/
theorem referenceLatticeTorusGaussianExpectation_eq_band_of_lowerCutoff_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (h : ℤ)
    (hIR : ∀ k, referenceLatticeTorusScaleCutoff χ B h k = 0) :
    gaussianCovarianceFunctional (referenceLatticeTorusBandCovariance χ B hB h N N) =
      gaussianExpectationLinearMap (referenceLatticeTorusFullKernel χ B hB N)
        (referenceLatticeTorusFullKernelDet_ne_zero χ B hB N) := by
  rw [referenceLatticeTorusBandCovariance_eq_full_of_lowerCutoff_zero χ B hB N h hIR,
    ← referenceLatticeTorusFullKernel_inv_transpose]
  exact gaussianCovarianceFunctional_eq_gaussianExpectation _ _

/-- The source contraction on `ℝ²/Bℤ²`: `(C_ω A)_{ij} = |det B|⁻¹ m_ω(k_i) Â(k_i - k_j)`. -/
theorem referenceLatticeTorusSourceContraction_apply (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (aHat : (ℤ × ℤ) → ℂ)
    (i j : Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) :
    (referenceLatticeTorusCovarianceMatrix χ B hB N ω *
      referenceLatticeTorusMultiplicationMatrix χ B hB N aHat) i j =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        referenceLatticePropagatorMultiplier χ B hB N ω
          (referenceLatticeModeEnumeration χ B hB N i) *
        aHat ((referenceLatticeModeEnumeration χ B hB N i).1 -
          (referenceLatticeModeEnumeration χ B hB N j).1) :=
  referenceLatticeCarrierSourceContraction_apply (referenceLatticeDatum χ B hB N) ω aHat i j

/-! ### The square instance -/

/-- The square band covariance is the carrier band covariance at the square datum. -/
theorem referenceUV_bandCovariance_eq_carrier (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ) :
    referenceUV_bandCovariance L hL h N M =
      referenceLatticeCarrierDiagonalCovariance (referenceLatticeSquareDatum L hL M)
        (fun ω k => referenceDensityScalePropagator L N ω k -
          referenceDensityScalePropagator L h ω k) := rfl

/-- The square source contraction is the carrier contraction at the square datum. -/
theorem referenceDensityTorusSourceContraction_apply_of_carrier (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ)
    (i j : Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) :
    (referenceDensityTorusCovarianceMatrix L hL N ω *
      referenceDensityTorusMultiplicationMatrix L hL N aHat) i j =
      ((L : ℂ) ^ 2)⁻¹ *
        referenceDensityPropagatorMultiplier L hL N ω (referenceDensityModeEnumeration L hL N i) *
        aHat ((referenceDensityModeEnumeration L hL N i).1 -
          (referenceDensityModeEnumeration L hL N j).1) :=
  referenceLatticeCarrierSourceContraction_apply (referenceLatticeSquareDatum L hL N) ω aHat i j

/-- **The square band covariance is the instance `B = L • 1`.** -/
theorem referenceLatticeTorusBandCovariance_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (h N : ℤ) (M : ℕ) :
    HEq (referenceLatticeTorusBandCovariance referenceLatticeHoneycombProfile (L • 1) hB h N M)
      (referenceUV_bandCovariance L hL h N M) := by
  have hm : (fun ω k =>
      referenceLatticeTorusScalePropagator referenceLatticeHoneycombProfile (L • 1) N ω k -
        referenceLatticeTorusScalePropagator referenceLatticeHoneycombProfile (L • 1) h ω k) =
      (fun ω k => referenceDensityScalePropagator L N ω k -
        referenceDensityScalePropagator L h ω k) := by
    funext ω k
    rw [referenceLatticeTorusScalePropagator_smul_one_eq hL.ne',
      referenceLatticeTorusScalePropagator_smul_one_eq hL.ne']
  rw [referenceLatticeTorusBandCovariance, hm, referenceUV_bandCovariance_eq_carrier]
  exact congr_arg_heq (fun D => referenceLatticeCarrierDiagonalCovariance D
    (fun ω k => referenceDensityScalePropagator L N ω k -
      referenceDensityScalePropagator L h ω k)) (referenceLatticeDatum_smul_one_eq hL hB M)

end TiltedIsing.Impl.RG
