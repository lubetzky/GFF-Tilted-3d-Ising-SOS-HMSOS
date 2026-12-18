-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSource
import TiltedIsing.Impl.RG.ReferenceLatticeCarrierWickExpansion
import Mathlib.Tactic

/-! # Constant sources on the two-chirality carrier -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The full covariance determinant with independent constant chiral sources factors
into the two finite constant-source determinants. -/
theorem referenceLatticeFullConstantSource_det
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    Matrix.det (1 - referenceLatticeCarrierFullCovariance D *
      Matrix.diagonal (fun i => (D.volume⁻¹ * z (referenceLatticeCarrierDecode D i).1))) =
      referenceLatticeConstantSourceFactor D true (z true) *
        referenceLatticeConstantSourceFactor D false (z false) := by
  have hm : 1 - referenceLatticeCarrierFullCovariance D *
      Matrix.diagonal (fun i => (D.volume⁻¹ * z (referenceLatticeCarrierDecode D i).1)) =
      Matrix.diagonal (fun i => 1 - z (referenceLatticeCarrierDecode D i).1 *
        D.multiplier (referenceLatticeCarrierDecode D i).1
          (referenceLatticeCarrierDecode D i).2) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [referenceLatticeCarrierFullCovariance, Matrix.diagonal_mul_diagonal,
        D.volume_ne_zero, mul_assoc, mul_comm, mul_left_comm]
    · simp [referenceLatticeCarrierFullCovariance, Matrix.diagonal_mul_diagonal, h]
  rw [hm, Matrix.det_diagonal]
  have he : (∏ i, (1 - z (referenceLatticeCarrierDecode D i).1 *
        D.multiplier (referenceLatticeCarrierDecode D i).1
          (referenceLatticeCarrierDecode D i).2)) =
      ∏ k : ReferenceLatticeCarrierFieldMode D, (1 - z k.1 * D.multiplier k.1 k.2) := by
    exact Fintype.prod_equiv (referenceLatticeCarrierFieldModeEquiv D).symm _ _ (fun _ => rfl)
  rw [he]
  simp [ReferenceLatticeCarrierFieldMode, Fintype.prod_prod_type,
    referenceLatticeConstantSourceFactor, Fintype.prod_bool, mul_comm]

/-- The two zero-frequency density matrices form a diagonal constant-source matrix. -/
theorem referenceLatticeFullConstantSource_matrix
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    (D.volume * z true) • referenceLatticeCarrierDensityMatrix D true 0 +
      (D.volume * z false) • referenceLatticeCarrierDensityMatrix D false 0 =
    Matrix.diagonal (fun i => D.volume⁻¹ * z (referenceLatticeCarrierDecode D i).1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    cases h : (referenceLatticeCarrierDecode D i).1 <;>
      simp [referenceLatticeCarrierDensityMatrix, Matrix.diagonal_apply, h,
        D.densityNorm_eq, pow_two, D.volume_ne_zero] <;> field_simp [D.volume_ne_zero]
  · have hne : (referenceLatticeCarrierDecode D i).2.1 ≠
        (referenceLatticeCarrierDecode D j).2.1 ∨
        (referenceLatticeCarrierDecode D i).1 ≠ (referenceLatticeCarrierDecode D j).1 := by
      by_contra h
      push_neg at h
      apply hij
      apply (referenceLatticeCarrierFieldModeEquiv D).symm.injective
      exact Prod.ext h.2 (Subtype.ext h.1)
    rcases hne with hmode | hchiral
    · have hdiff : ((referenceLatticeCarrierDecode D i).2.1.1 -
          (referenceLatticeCarrierDecode D j).2.1.1,
          (referenceLatticeCarrierDecode D i).2.1.2 -
          (referenceLatticeCarrierDecode D j).2.1.2) ≠ (0 : ℤ × ℤ) := by
        intro he
        apply hmode
        exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst he))
          (sub_eq_zero.mp (congrArg Prod.snd he))
      simp [referenceLatticeCarrierDensityMatrix, Matrix.diagonal_apply, hij, hdiff]
    · cases hi : (referenceLatticeCarrierDecode D i).1 <;>
        cases hj : (referenceLatticeCarrierDecode D j).1 <;>
        simp_all [referenceLatticeCarrierDensityMatrix, Matrix.diagonal_apply]

/-- The full Gaussian integral with independent constant chiral sources is the
product of the two chiral determinant factors. -/
theorem referenceLatticeFullConstantSource_gaussian
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    referenceDensityFiniteGaussianIntegral (referenceLatticeCarrierFullKernel D)
      ((D.volume * z true) • referenceLatticeCarrierDensityMatrix D true 0 +
        (D.volume * z false) • referenceLatticeCarrierDensityMatrix D false 0)
      (referenceLatticeCarrierFullKernelDet_ne_zero D) =
    referenceLatticeConstantSourceFactor D true (z true) *
      referenceLatticeConstantSourceFactor D false (z false) := by
  rw [referenceLatticeFullConstantSource_matrix, referenceDensityFiniteGaussianIntegral_eq_det]
  have hi : (referenceLatticeCarrierFullKernel D)⁻¹ = referenceLatticeCarrierFullCovariance D := by
    exact Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullCovariance_det_ne_zero D))
  rw [hi, referenceLatticeFullConstantSource_det]

private theorem referenceLattice_bilinearExp_add {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n (B + C) = bilinearExp n B * bilinearExp n C := by
  have h := grassmannExp_add_of_commute (bilinearForm n B) (bilinearForm n C)
    (bilinearForm_even B) (grassmannScalarPart_bilinearForm_eq_zero B)
    (bilinearForm_even C) (grassmannScalarPart_bilinearForm_eq_zero C)
    (bilinearForm_commute B (bilinearForm n C))
  have hfree (M : Matrix (Fin n) (Fin n) ℂ) :
      grassmannExp (bilinearForm n M) (bilinearForm_even M)
        (grassmannScalarPart_bilinearForm_eq_zero M) = bilinearExp n M := by
    rw [grassmannExp_eq_nilpotent_exp]
    rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero M)]
    unfold bilinearExp finiteExp
    apply Finset.sum_congr rfl
    intro j hj
    symm
    calc
      ((Nat.factorial j : ℂ)⁻¹) • bilinearForm n M ^ j =
          (((Nat.factorial j : ℚ)⁻¹ : ℂ) • bilinearForm n M ^ j) := by
            congr 1
      _ = ((Nat.factorial j : ℚ)⁻¹) • bilinearForm n M ^ j := by
            rw [← Rat.cast_inv]
            exact grassmann_rat_smul _ _
  calc
    bilinearExp n (B + C) = grassmannExp (bilinearForm n (B + C))
        (bilinearForm_even (B + C))
        (grassmannScalarPart_bilinearForm_eq_zero (B + C)) := (hfree (B + C)).symm
    _ = grassmannExp (bilinearForm n B + bilinearForm n C)
        (GrassmannEven.add (bilinearForm_even B) (bilinearForm_even C))
        (grassmannScalarPart_add_eq_zero
          (grassmannScalarPart_bilinearForm_eq_zero B)
          (grassmannScalarPart_bilinearForm_eq_zero C)) := by
        congr 1
        exact bilinearForm_add B C
    _ = grassmannExp (bilinearForm n B) (bilinearForm_even B)
          (grassmannScalarPart_bilinearForm_eq_zero B) *
        grassmannExp (bilinearForm n C) (bilinearForm_even C)
          (grassmannScalarPart_bilinearForm_eq_zero C) := h
    _ = bilinearExp n B * bilinearExp n C := by rw [hfree B, hfree C]

/-- Independent source exponentials have a Gaussian expectation equal to the
product of the two constant-source chiral determinants. -/
theorem referenceLatticeFullConstantSource_exponential_product
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (bilinearExp _ (-(D.volume * z true) • referenceLatticeCarrierDensityMatrix D true 0) *
        bilinearExp _ (-(D.volume * z false) • referenceLatticeCarrierDensityMatrix D false 0)) =
    referenceLatticeConstantSourceFactor D true (z true) *
      referenceLatticeConstantSourceFactor D false (z false) := by
  rw [← referenceLattice_bilinearExp_add]
  have hm : -(D.volume * z true) • referenceLatticeCarrierDensityMatrix D true 0 +
      -(D.volume * z false) • referenceLatticeCarrierDensityMatrix D false 0 =
      -((D.volume * z true) • referenceLatticeCarrierDensityMatrix D true 0 +
        (D.volume * z false) • referenceLatticeCarrierDensityMatrix D false 0) := by
    ext i j
    simp [add_comm]
  rw [hm]
  exact referenceLatticeFullConstantSource_gaussian D z

/-- Expanding both independent sources gives a finite double sum of actual
carrier Gaussian moments. -/
theorem referenceLatticeFullConstantSource_moment_sum
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    (∑ m ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
      ∑ n ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
        ((m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹) *
          gaussianExpectation (referenceLatticeCarrierFullKernel D)
            (referenceLatticeCarrierFullKernelDet_ne_zero D)
            ((bilinearForm _ (-(D.volume * z true) •
              referenceLatticeCarrierDensityMatrix D true 0)) ^ m *
             (bilinearForm _ (-(D.volume * z false) •
              referenceLatticeCarrierDensityMatrix D false 0)) ^ n)) =
      referenceLatticeConstantSourceFactor D true (z true) *
        referenceLatticeConstantSourceFactor D false (z false) := by
  rw [← referenceLatticeFullConstantSource_exponential_product]
  simp only [bilinearExp, finiteExp, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← gaussianExpectationLinearMap_apply,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The finite double sum in independent source variables uses powers of the
actual zero-frequency density modes. -/
theorem referenceLatticeFullConstantSource_density_moments
    (D : ReferenceLatticeCarrierDatum) (z : Bool → ℂ) :
    (∑ m ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
      ∑ n ∈ Finset.range (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1),
        ((m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹) *
          (-(D.volume * z true)) ^ m * (-(D.volume * z false)) ^ n *
          gaussianExpectation (referenceLatticeCarrierFullKernel D)
            (referenceLatticeCarrierFullKernelDet_ne_zero D)
            (referenceLatticeCarrierDensityFourier D true 0 ^ m *
              referenceLatticeCarrierDensityFourier D false 0 ^ n)) =
      referenceLatticeConstantSourceFactor D true (z true) *
        referenceLatticeConstantSourceFactor D false (z false) := by
  have hs (c : ℂ) (M : Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ) :
      bilinearForm _ (c • M) = c • bilinearForm _ M := by
    simp [bilinearForm, Matrix.smul_apply, Finset.smul_sum, smul_smul]
  rw [← referenceLatticeFullConstantSource_moment_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [hs, smul_pow, smul_mul_smul_comm,
    ← gaussianExpectationLinearMap_apply, map_smul, smul_eq_mul,
    referenceLatticeCarrierDensityFourier]
  ring

end TiltedIsing.Impl.RG
