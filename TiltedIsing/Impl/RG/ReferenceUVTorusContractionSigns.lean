-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientChart
import Mathlib.Tactic

/-! # Lift signs of the finite BBF contraction

Each contracted occurrence contributes its twist
exactly once, either on a tree covariance or in the residual determinant.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private def twistMatrix {q : ℕ} (a b : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => a i * C i j * b j

private theorem det_twistMatrix {q : ℕ} (a b : Fin q → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    (twistMatrix a b C).det = ((∏ i, a i) * ∏ j, b j) * C.det := by
  let A : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => a i * C i j
  have h : twistMatrix a b C = Matrix.of (fun i j => b j * A i j) := by
    ext i j
    simp [twistMatrix, A, mul_comm]
  rw [h, Matrix.det_mul_row b A]
  change (∏ j, b j) * (Matrix.of fun i j => a i * C i j).det = _
  rw [Matrix.det_mul_column a C]
  ring

private theorem contraction_twist {q r : ℕ} (H : ContractionHistory q r)
    (a b : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (D : Matrix (Fin (q-r)) (Fin (q-r)) ℂ) :
    contractionCovarianceProduct (twistMatrix a b C) H *
      (twistMatrix (a ∘ contractionResidualBlack H) (b ∘ contractionResidualWhite H) D).det =
    ((∏ i, a i) * ∏ j, b j) *
      (contractionCovarianceProduct C H * D.det) := by
  induction r generalizing q with
  | zero =>
    simpa only [contractionCovarianceProduct, contractionResidualBlack, contractionResidualWhite,
      Function.Embedding.refl_apply, Function.comp_def, one_mul] using det_twistMatrix a b D
  | succ r ih =>
    cases q with
    | zero => exact nomatch H
    | succ q =>
      rcases H with ⟨i, j, H⟩
      let E : Fin (q-r) ≃ Fin (q+1-(r+1)) := finCongr (Nat.succ_sub_succ_eq_sub q r).symm
      let D' := D.submatrix E E
      have hdet :
          (twistMatrix (a ∘ contractionResidualBlack
              (show ContractionHistory (q+1) (r+1) from (i,j,H)))
            (b ∘ contractionResidualWhite (show ContractionHistory (q+1) (r+1) from (i,j,H)))
            D).det =
          (twistMatrix ((a ∘ i.succAbove) ∘ contractionResidualBlack H)
            ((b ∘ j.succAbove) ∘ contractionResidualWhite H) D').det := by
        rw [← Matrix.det_submatrix_equiv_self E]
        congr 1
      rw [hdet]
      change (a i * C i j * b j *
          contractionCovarianceProduct (twistMatrix (a ∘ i.succAbove) (b ∘ j.succAbove)
            (C.submatrix i.succAbove j.succAbove)) H) * _ = _
      rw [mul_assoc (a i * C i j * b j), ih, Matrix.det_submatrix_equiv_self E,
        Fin.prod_univ_succAbove a i, Fin.prod_univ_succAbove b j]
      simp only [contractionCovarianceProduct, Function.comp_def]
      ring

/-- The pointwise BBF contraction transforms by the product over all
contracted occurrences. The interpolation factors carry no lift sign. -/
theorem referenceUV_bbfContraction_mul_endpointFactors
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (b w : Fin q → V) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (a d : Fin q → ℂ) (hC : ∀ i j, C' i j = a i * C i j * d j)
    (s : S → ℝ) :
    contractionCovarianceProduct C' H * (wickResidualMatrix S b w C' s H).det =
      ((∏ i, a i) * ∏ j, d j) *
        (contractionCovarianceProduct C H * (wickResidualMatrix S b w C s H).det) := by
  have h₁ : C' = twistMatrix a d C := Matrix.ext hC
  have h₂ : wickResidualMatrix S b w C' s H =
      twistMatrix (a ∘ contractionResidualBlack H) (d ∘ contractionResidualWhite H)
        (wickResidualMatrix S b w C s H) := by
    ext i j
    simp only [wickResidualMatrix, hC, twistMatrix, Matrix.of_apply, Function.comp_apply]
    ring
  rw [h₂, h₁]
  exact contraction_twist H a d C _

/-- Image shifts act on the selected logarithm by one sign for every
contracted endpoint, through the actual finite-band covariance. -/
theorem referenceUV_markedDensity_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) :
    referenceUV_markedDensity A id id e
      (referenceUV_torusOccurrenceCovariance L hL M h n χ χ'
        (fun i => x i + (L * ((a i).1 : ℝ), L * ((a i).2 : ℝ)))
        (fun i => y i + (L * ((b i).1 : ℝ), L * ((b i).2 : ℝ)))) u S H =
      ((∏ i, referenceDensityTorusImageSign (a i)) *
        ∏ j, referenceDensityTorusImageSign (b j)) *
        referenceUV_markedDensity A id id e
          (referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y) u S H := by
  let C := referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y
  let C' := referenceUV_torusOccurrenceCovariance L hL M h n χ χ'
    (fun i => x i + (L * ((a i).1 : ℝ), L * ((a i).2 : ℝ)))
    (fun i => y i + (L * ((b i).1 : ℝ), L * ((b i).2 : ℝ)))
  let F := (∏ i, referenceDensityTorusImageSign (a i)) *
    ∏ j, referenceDensityTorusImageSign (b j)
  let K := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hcontract :
      contractionCovarianceProduct C' H *
        (∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C' s H).det) =
      F * (contractionCovarianceProduct C H *
        ∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C C' _ _ (referenceUV_torusOccurrenceCovariance_add_images L hL M h n χ χ' x y a b) s
  change referenceUV_markedDensity A id id e C' u S H =
    F * referenceUV_markedDensity A id id e C u S H
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), hcontract]
  ring

end TiltedIsing.Impl.RG
