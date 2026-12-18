-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalInsertion
public import TiltedIsing.Impl.RG.BulkFirstStepGaussianExponentialRecovery
public import TiltedIsing.Impl.RG.FirstSourcesCommonGaussian
import Mathlib.Tactic

/-! # The free covariance and slow reconstruction on actual input occurrences

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. In contrast to an arbitrary covariance supplied to a Wick
check, the matrix here is the original free Green kernel at the actual
white and black endpoints of the complete canonical input family.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

variable {I : Type*} [Fintype I] [LinearOrder I] {n t : I → ℕ}

/-- The original black-column Fourier coordinates of the complete input
occurrence family; repeated physical vertices remain repeated labels. -/
noncomputable def firstBulkPatchColumns
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (j : Fin (Fintype.card (Σ i, Fin (n i)))) : ℤ × ℤ :=
  selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
    (firstTreePatchEnum n j).2)

/-- Actual full free covariance on the original input occurrences,
before any selected-matrix transformation or cutoff splitting. -/
noncomputable def firstBulkPatchFreeCovariance
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (w : LiquidHoneycombWeights) :
    Matrix (Fin (Fintype.card (Σ i, Fin (n i))))
      (Fin (Fintype.card (Σ i, Fin (n i)))) ℂ :=
  fun i j => freeGreenKernel w (firstBulkPatchColumns S j-firstTreePatchRows S i)

/-- The Fourier coordinates reconstruct precisely the frozen physical
inverse kernel, with white rows and black columns. -/
theorem firstBulkPatchFreeCovariance_physical
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (w : LiquidHoneycombWeights)
    (i j : Fin (Fintype.card (Σ i, Fin (n i)))) :
    firstBulkPatchFreeCovariance S w i j =
      planeInverseKernel w
        ((S (firstTreePatchEnum n i).1).white (firstTreePatchEnum n i).2)
        ((S (firstTreePatchEnum n j).1).black (firstTreePatchEnum n j).2) := by
  unfold firstBulkPatchFreeCovariance firstBulkPatchColumns firstTreePatchRows
    firstTreePatchWhitePosition planeInverseKernel selectedPatchFourierCoord
  congr 1
  ext <;> simp <;> omega

/-- Original complete insertion, using the actual common occurrence
indices and original word at every vertex. -/
noncomputable def firstBulkOriginalInsertion
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (word : ∀ i, List (Fin (n i) × Bool)) (coefficient : I → ℂ) :
    Algebra (Fintype.card (Σ i, Fin (n i))) :=
  ∑ i, coefficient i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ
    (if x.2 then blackVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)
      else whiteVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)))).prod

/-- Slow convolution coefficients of the actual Gaussian black slots.
The `sqrt radius` normalization is the one in the original source field. -/
noncomputable def firstBulkOriginalSlowBlack
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : Fin (Fintype.card (Σ i, Fin (n i)))) (j : Fin d) : ℂ :=
  (Real.sqrt radius : ℂ) * firstIntegrationExternalKernel D.weights ζ (2*radius) 0
    (firstTreePatchRows S i-site j)

/-- Slow convolution coefficients of the actual Gaussian white slots,
with the reciprocal normalization paired with the black slots. -/
noncomputable def firstBulkOriginalSlowWhite
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : Fin (Fintype.card (Σ i, Fin (n i)))) (j : Fin d) : ℂ :=
  ((Real.sqrt radius)⁻¹ : ℂ) * firstIntegrationExternalKernel D.weights ζ (2*radius) 0
    (firstBulkPatchColumns S i-site j)

/-- Coordinate expansion in the two original colour blocks. -/
theorem firstBulkTwoColourVector_eq_sum {d : ℕ} (f g : Fin d → ℂ) :
    firstTreeTwoColourVector f g =
      (∑ j, f j • blackVector j) + ∑ j, g j • whiteVector j := by
  let v := firstTreeTwoColourVector f g
  have hs := (Pi.basisFun ℂ (Fin (2*d))).sum_repr v
  have he : (∑ k : Fin (2*d), v k • (Pi.basisFun ℂ (Fin (2*d))) k) =
      ∑ k : Fin (d+d), Fin.append f g k •
        (Pi.basisFun ℂ (Fin (2*d))) (Fin.cast (two_mul d).symm k) := by
    apply Fintype.sum_equiv (finCongr (two_mul d))
    intro k
    simp [v,firstTreeTwoColourVector]
  change (∑ k : Fin (2*d), v k • (Pi.basisFun ℂ (Fin (2*d))) k) = v at hs
  rw [he,Fin.sum_univ_add] at hs
  convert hs.symm using 2 <;> apply Finset.sum_congr rfl <;> intro j hj
  · simp only [Fin.append_left]
    congr 1
    simp only [Pi.basisFun_apply,blackVector]
    congr 1
  · simp only [Fin.append_right]
    congr 1
    simp only [Pi.basisFun_apply,whiteVector]
    congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Each original full vector is exactly fast plus the independently
defined slow convolution. This includes the source's reciprocal square
root normalizations on the two colours. -/
theorem firstBulkOriginalFullVector_fastSlow
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : I) (x : Fin (n i) × Bool) :
    firstBulkFastSlowMap (firstBulkOriginalSlowBlack S D ζ radius site)
      (firstBulkOriginalSlowWhite S D ζ radius site)
      (if x.2 then blackVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)
        else whiteVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)) =
    firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius 1 site)
      (⟨i,x.1⟩,x.2) := by
  rcases x with ⟨j,b⟩
  cases b <;>
    simp [firstBulkFastSlowMap,firstBulkColourLinearMap_black,firstBulkColourLinearMap_white,
      firstBulkOriginalSlowBlack,firstBulkOriginalSlowWhite,firstBulkPatchColumns,
      firstTreePatchRows,firstTreePatchWhitePosition,firstTreePatchFullVector,
      firstTreePatchOriginalExternal,div_eq_mul_inv]
  all_goals rw [Equiv.apply_symm_apply,firstBulkTwoColourVector_eq_sum]
  all_goals simp

set_option backward.isDefEq.respectTransparency false in
/-- The complete common Gaussian insertion is the field substitution
of the original insertion. This is equality in the exterior algebra,
before integration, exponentiation, or absolute estimates. -/
theorem firstBulkOriginalInsertion_fastSlow
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (word : ∀ i, List (Fin (n i) × Bool)) (coefficient : I → ℂ)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) :
    ExteriorAlgebra.map (firstBulkFastSlowMap (firstBulkOriginalSlowBlack S D ζ radius site)
      (firstBulkOriginalSlowWhite S D ζ radius site))
        (firstBulkOriginalInsertion S word coefficient) =
    ∑ i, firstSourceCommonGaussianVertex S word D ζ radius 1 site coefficient i := by
  simp only [firstBulkOriginalInsertion,map_sum,map_smul,map_list_prod,List.map_map,
    Function.comp_def,ExteriorAlgebra.map_apply_ι,firstBulkOriginalFullVector_fastSlow,
    firstSourceCommonGaussianVertex]

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the remaining field of the actual common Gaussian
exponential gives the original insertion with the reconstructed
covariance. Arbitrary source/interacting words and repeated endpoints
are allowed, and both Gaussian covariances may be singular. -/
theorem firstBulkCommonGaussian_slow_integral
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (word : ∀ i, List (Fin (n i) × Bool)) (coefficient : I → ℂ)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (C₁ : Matrix (Fin d) (Fin d) ℂ) :
    gaussianCovarianceFunctional C₁
      (externalCovarianceFunctional (firstTreePatchOriginalCovariance S D)
        (NormedSpace.exp (∑ i, firstSourceCommonGaussianVertex S word D ζ radius 1 site coefficient i))) =
    gaussianCovarianceFunctional
      (firstTreePatchOriginalCovariance S D + firstBulkColourPullback C₁
        (firstBulkOriginalSlowBlack S D ζ radius site)
        (firstBulkOriginalSlowWhite S D ζ radius site))
      (NormedSpace.exp (firstBulkOriginalInsertion S word coefficient)) := by
  rw [← firstBulkOriginalInsertion_fastSlow]
  exact firstBulkGaussian_fastSlow_exponential _ _ _ _ _

end TiltedIsing.Impl.RG
