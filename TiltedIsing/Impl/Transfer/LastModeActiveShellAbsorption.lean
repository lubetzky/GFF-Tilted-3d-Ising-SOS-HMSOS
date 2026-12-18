-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Quadratic normalization as discarded modes leave the cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem lastMode_projectedDiagonalGaussian {n : ℕ}
    (S : Finset (Fin n)) (g : Fin n → ℂ) (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X) =
      gaussianCovarianceFunctional (Matrix.diagonal fun i => if i ∈ S then g i else 0) X := by
  let U : Fin n → Fin n → ℂ := fun i => if i ∈ S then Pi.single i 1 else 0
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, U i a * Matrix.diagonal g a b * U j b) =
      Matrix.diagonal (fun i => if i ∈ S then g i else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;>
        simp [U, hi, Pi.single_apply, ite_mul, mul_ite, Matrix.diagonal_apply, eq_comm]
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [U, hi, hj, Pi.single_apply, ite_mul, mul_ite, Matrix.diagonal_apply, hij,
          eq_comm]
  have h := firstStepGaussianLinearFunctional_naturality (Matrix.diagonal g) U U
  rw [hC] at h
  exact LinearMap.congr_fun h X

private theorem lastMode_activeProjection_jet {n : ℕ}
    (S : Finset (Fin n)) (jet : Fin n → ℂ) (hjet : ∀ i, i ∉ S → jet i = 0) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
        (bilinearExp n (movingSlowJetKernel jet)) =
      bilinearExp n (movingSlowJetKernel jet) := by
  classical
  have hform : bilinearForm n (movingSlowJetKernel jet) = ∑ i, jet i • pair i i := by
    simp [bilinearForm, movingSlowJetKernel, Matrix.diagonal_apply, ite_smul]
  simp only [bilinearExp, hform]
  suffices h : ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
      (∑ i, jet i • pair i i) = ∑ i, jet i • pair i i by
    simp only [finiteExp, map_sum, map_smul, map_pow, h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · change ExteriorAlgebra.map _ (jet i •
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
    simp [hi]
    rfl
  · simp [hjet i hi]

/-- A nonzero diagonal inverse kernel represents the same functional as its
covariance matrix in the normalized Berezin density. -/
theorem lastMode_diagonalGaussian_eq_density {n : ℕ}
    (μ χ : Fin n → ℂ) (hμ : ∀ i, μ i ≠ 0) (hχ : ∀ i, χ i ≠ 0) (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      movingSlowGaussianDensity (movingSlowQuadraticKernel μ χ) X := by
  let d i := μ i / χ i
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (hμ i) (hχ i)
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hinv : (Matrix.diagonal d)⁻¹.transpose = Matrix.diagonal (fun i => χ i / μ i) := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
    congr 1
    funext i
    have hu : IsUnit d := (Pi.isUnit_iff).mpr fun j => (isUnit_iff_ne_zero).mpr (hd j)
    have hr : Ring.inverse d i = (d i)⁻¹ := by
      calc
        _ = ((hu.unit⁻¹ : (Fin n → ℂ)ˣ) : Fin n → ℂ) i :=
          congrFun (Ring.inverse_unit hu.unit) i
        _ = (↑((hu.apply i).unit⁻¹) : ℂ) := hu.val_inv_apply i
        _ = _ := by simp
    rw [hr, show d i = μ i / χ i from rfl, inv_div]
  rw [← hinv, gaussianCovarianceFunctional_eq_gaussianExpectation _ hdet,
    gaussianExpectationLinearMap_apply]
  rfl

/-- Absorb the quadratic jet on the active part of the fixed discarded array.
Outside the cutoff, both Gaussian multipliers vanish and the mode
contributes the unit determinant ratio (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_activeGaussian_absorption_of_nonzero {n : ℕ}
    (χ μ ν jet : Fin n → ℂ)
    (hμ : ∀ i, χ i ≠ 0 → μ i ≠ 0) (hν : ∀ i, χ i ≠ 0 → ν i ≠ 0)
    (hjet : ∀ i, μ i - ν i = χ i * jet i)
    (hzero : ∀ i, χ i = 0 → jet i = 0)
    (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      (∏ i, if χ i = 0 then 1 else ν i / μ i) *
        gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / ν i)
          (X * bilinearExp n (movingSlowJetKernel jet)) := by
  classical
  let S := Finset.univ.filter (fun i => χ i ≠ 0)
  have hm (i : Fin n) : i ∈ S ↔ χ i ≠ 0 := by simp [S]
  let fill (a : Fin n → ℂ) i := if i ∈ S then a i else 1
  have hfill (a : Fin n → ℂ) (ha : ∀ i, χ i ≠ 0 → a i ≠ 0) (i : Fin n) :
      fill a i ≠ 0 := by
    by_cases hi : i ∈ S
    · simpa [fill, hi] using ha i ((hm i).mp hi)
    · simp [fill, hi]
  have hχ' := hfill χ (fun _ h => h)
  have hμ' := hfill μ hμ
  have hν' := hfill ν hν
  have hzero' (i : Fin n) (hi : i ∉ S) : jet i = 0 :=
    hzero i (by simpa only [hm, not_not] using hi)
  have hjet' (i : Fin n) : fill μ i - fill ν i = fill χ i * jet i := by
    by_cases hi : i ∈ S
    · simpa only [fill, ite_eq_left hi] using hjet i
    · simp [fill, hi, hzero' i hi]
  have hdet (a : Fin n → ℂ) (ha : ∀ i, fill a i ≠ 0) :
      (movingSlowQuadraticKernel (fill a) (fill χ)).det ≠ 0 := by
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (ha i) (hχ' i)
  have hcov (a : Fin n → ℂ) :
      (fun i => if i ∈ S then fill χ i / fill a i else 0) = fun i => χ i / a i := by
    funext i
    by_cases hi : i ∈ S
    · simp [fill, hi]
    · have hz : χ i = 0 := by simpa only [hm, not_not] using hi
      simp [hi, hz]
  have hratio : (∏ i, fill ν i / fill μ i) = ∏ i, if χ i = 0 then 1 else ν i / μ i := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : χ i = 0 <;> simp [fill, hm, hi]
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  let A := bilinearExp n (movingSlowJetKernel jet)
  have hA : P A = A := lastMode_activeProjection_jet S jet hzero'
  have h := movingSlowGaussian_reorganization (fill μ) (fill ν) (fill χ) jet
    hχ' hjet' (hdet μ hμ') (hdet ν hν') (P X)
  rw [movingSlowGaussian_determinantRatio _ _ _ hμ' hχ', hratio,
    ← lastMode_diagonalGaussian_eq_density _ _ hμ' hχ',
    ← lastMode_diagonalGaussian_eq_density _ _ hν' hχ',
    show P X * A = P (X * A) by rw [map_mul, hA],
    lastMode_projectedDiagonalGaussian, lastMode_projectedDiagonalGaussian, hcov, hcov] at h
  exact h

end TiltedIsing.Impl.Transfer
