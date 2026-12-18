-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepTorusGram
public import TiltedIsing.Impl.RG.FirstTreesCumulant
public import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
public import TiltedIsing.Impl.RG.FiniteTorusPrescribedEvenBridge
public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance
public import TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import Mathlib.Tactic

/-! # Finite-torus BBF comparison for the actual fast covariance

The finite occurrence contraction uses the actual shifted-grid fast covariance.  The signed
forest identity is the local finite-carrier specialization of the proved `renormalizedVertexCumulant`
identity; its whole residual determinant is bounded by the local Gram–Hadamard theorem.  The
torus Gram vectors come from the actual twisted grid (the proof of Theorem 5.15 [`thm:torus-first-step`]).

This module makes the finite kernel contraction and its positive BBF sum explicit.  The actual
connected cumulant of scalar-weighted occurrence words is identified with the kernel contraction
by multilinearity; `torusFirstTrees_patternTerm_eq_scalar_occurrenceWord` supplies the actual
torus-pattern insertion words and coefficients.
-/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers

/-- The full labelled pairing used by a finite-torus occurrence expansion.  The covariance
orientation agrees with the black-row/white-column convention: the entry from `x` to `y` is the
actual shifted-grid kernel at `(position y, position x)`. -/
@[expose] noncomputable def torusFirstTreesFastPairing
    {L X : Type} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (position : X → ℤ × ℤ) :
    (L × X) → (L × X) → ℂ := fun x y =>
  torusFirstStepFastGridCovariance D Γ τ (position y.2) (position x.2)

/-- Complete occurrence tuple for the integrated and retained fields. -/
@[expose] def torusFirstTreesOccurrences {L X : Type} {q n : ℕ}
    (z : Fin (q + q) → L × X) (α : Fin n → L) (x : Fin n → X) :
    Fin (q + q + n) → L × X :=
  Fin.append z (fun i => (α i, x i))

/-- Product of the actual input kernels in their original complete-word order. -/
@[expose] noncomputable def torusFirstTreesInputProduct
    {L X : Type} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (y : Fin N → L × X) : ℂ :=
  ∏ i, K i (fun j => (y ((a.words i).get j)).1)
    (fun j => (y ((a.words i).get j)).2)

/-- The occurrence covariance matrix selected by the complete internal position tuple. -/
@[expose] noncomputable def torusFirstTreesOccurrenceCovariance
    {L X : Type} {q : ℕ} (g : (L × X) → (L × X) → ℂ)
    (z : Fin (q + q) → L × X) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => g (z (Fin.castAdd q i)) (z (Fin.natAdd q j))

/-- The finite-torus kernel contraction of a complete occurrence family. -/
@[expose] noncomputable def torusFirstTreesKernelContraction
    {L X : Type} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) : ℂ :=
  ∑' z : Fin (q + q) → L × X,
    torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
      renormalizedVertexCumulant a (torusFirstTreesOccurrenceCovariance g z)

/-- The actual finite Gaussian connected cumulant of scalar-weighted complete occurrence words,
with a prescribed external coefficient. The covariance is evaluated at the finite-torus
occurrence positions. -/
@[expose] noncomputable def torusFirstTreesActualPatternCumulantTerm
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (c : Fin s → ℂ) : ℂ :=
  (monomialBasis n).coord (renormalizedExternalMonomial n)
    (gaussianCovarianceJointCumulant C
      (fun i => c i • a.insertion
        (gaussianPhysicalSourceVectors id id (renormalizedExternalVectors n)) i))

/-- Sum the actual multi-node connected cumulant over the finite internal torus occurrence
positions. Every argument is the actual scalar multiple of its original occurrence word; no
forest-defined substitute cumulant is used. -/
@[expose] noncomputable def torusFirstTreesActualPatternCumulantContraction
    {L X : Type} {s q n : ℕ} [Fintype L] [Fintype X]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) : ℂ :=
  ∑' z : Fin (q + q) → L × X,
    torusFirstTreesActualPatternCumulantTerm a
      (torusFirstTreesOccurrenceCovariance g z)
      (fun i => K i
        (fun j => (torusFirstTreesOccurrences z α x ((a.words i).get j)).1)
        (fun j => (torusFirstTreesOccurrences z α x ((a.words i).get j)).2))

/-- Multilinearity of the actual truncated expectation pulls one scalar from each complete
vertex before external-coefficient extraction. For a torus pattern, the scalar-times-occurrence
word equation in `TorusFirstTreesPatternOccurrences` supplies these arguments exactly. -/
theorem torusFirstTrees_actualPatternCumulantTerm_eq_scalar_mul
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (c : Fin s → ℂ) :
    torusFirstTreesActualPatternCumulantTerm a C c =
      (∏ i, c i) * renormalizedVertexCumulant a C := by
  let X : Fin s → GaussianExternalAlgebra q n := fun i =>
    a.insertion (gaussianPhysicalSourceVectors id id
      (renormalizedExternalVectors n)) i
  let K0 := windowGaussianKernel C.transpose
  have hK0 := windowGaussianKernel_det_ne_zero C.transpose
  have hmult : gaussianCovarianceJointCumulant C (fun i => c i • X i) =
      (∏ i, c i) • gaussianCovarianceJointCumulant C X := by
    change gaussianJointCumulant K0 hK0
        (fun i => gaussianOccurrenceLift (c i • X i)) =
      (∏ i, c i) • gaussianJointCumulant K0 hK0
        (fun i => gaussianOccurrenceLift (X i))
    simp only [map_smul]
    calc
      gaussianJointCumulant K0 hK0
          (fun i => c i • gaussianOccurrenceLift (X i)) =
          gaussianJointCumulantVertexMultilinear K0 hK0
            (fun i => c i • gaussianOccurrenceLift (X i)) := by
              rw [← gaussianJointCumulantVertexMultilinear_apply]
      _ = (∏ i, c i) • gaussianJointCumulantVertexMultilinear K0 hK0
            (fun i => gaussianOccurrenceLift (X i)) :=
          (gaussianJointCumulantVertexMultilinear K0 hK0).map_smul_univ c
            (fun i => gaussianOccurrenceLift (X i))
      _ = _ := by rw [gaussianJointCumulantVertexMultilinear_apply]
  rw [torusFirstTreesActualPatternCumulantTerm, hmult, map_smul, smul_eq_mul]
  rfl

/-- The actual multi-node connected cumulant of the finite-torus occurrence words equals its
signed BBF forest sum. Multilinearity first extracts the actual scalar coefficient from each
vertex, and the finite-torus forest identity then applies pointwise to the occurrence words. -/
theorem torusFirstTrees_actualCumulant_eq_kernelContraction
    {L X : Type} {s q n : ℕ} [Fintype L] [Fintype X] [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    torusFirstTreesActualPatternCumulantContraction a g K α x =
      torusFirstTreesKernelContraction a g K α x := by
  unfold torusFirstTreesActualPatternCumulantContraction torusFirstTreesKernelContraction
  apply tsum_congr
  intro z
  rw [torusFirstTrees_actualPatternCumulantTerm_eq_scalar_mul]
  rfl

theorem torusFirstTrees_finiteTorus_actualCumulant_signedForestIdentity
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    torusFirstTreesActualPatternCumulantContraction a
        (torusFirstTreesFastPairing D Γ τ position) K α x =
      ∑' z : Fin (q + q) → L × X,
        torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
          gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
            (torusFirstTreesOccurrenceCovariance
              (torusFirstTreesFastPairing D Γ τ position) z)
            (renormalizedExternalMonomial n) := by
  calc
    torusFirstTreesActualPatternCumulantContraction a
        (torusFirstTreesFastPairing D Γ τ position) K α x =
        torusFirstTreesKernelContraction a
          (torusFirstTreesFastPairing D Γ τ position) K α x :=
        torusFirstTrees_actualCumulant_eq_kernelContraction a
          (torusFirstTreesFastPairing D Γ τ position) K α x
    _ = _ := by
      unfold torusFirstTreesKernelContraction
      apply tsum_congr
      intro z
      rw [renormalizedVertexCumulant_eq_forest a heven]

/-- Positive signed-BBF sum. Every tree-line covariance is the actual one selected by `g`; the
remaining determinant cost is the exact Gram degree after its contracted occurrences are removed.
-/
@[expose] noncomputable def torusFirstTreesKernelWickMajorant
    {L X : Type} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (R : ℝ) (α : Fin n → L) (x : Fin n → X)
    (z : Fin (q + q) → L × X) : ℝ :=
  ‖torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x)‖ *
    ∑ S ∈ wickSpanningTrees (V := Fin s),
      ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ‖contractionCovarianceProduct (torusFirstTreesOccurrenceCovariance g z) h‖ *
          R ^ (2 * (q - S.toList.length))

/-- The finite-torus actual covariance contraction has the signed BBF forest expansion.  Both
position carriers are finite, so the displayed internal-label `tsum` is a finite sum. -/
theorem torusFirstTrees_finiteTorus_signedForestIdentity
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    torusFirstTreesKernelContraction a (torusFirstTreesFastPairing D Γ τ position)
        K α x =
      ∑' z : Fin (q + q) → L × X,
        torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
          gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
            (torusFirstTreesOccurrenceCovariance
              (torusFirstTreesFastPairing D Γ τ position) z)
            (renormalizedExternalMonomial n) := by
  unfold torusFirstTreesKernelContraction
  apply tsum_congr
  intro z
  rw [renormalizedVertexCumulant_eq_forest a heven]

/-- The normalized external coefficient used by `renormalizedVertexCumulant` has norm one. -/
private theorem torusFirstTreesExternalCoefficient_norm (n : ℕ) :
    ‖(monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))‖ = 1 := by
  simpa only [renormalizedExternalExtractionCost] using
    renormalizedExternalExtractionCost_eq_one n

private theorem torusFirstTreesExternalCoefficient_repr_norm (n : ℕ) :
    ‖(monomialBasis n).repr
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
      (renormalizedExternalMonomial n)‖ = 1 := by
  have h := torusFirstTreesExternalCoefficient_norm n
  rw [Module.Basis.coord_apply] at h
  exact h

/-- Gram–Hadamard bounds the entire interpolated residual determinant at one selected torus
position tuple. -/
private theorem torusFirstTreesVertexCumulant_le_gramMajorant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (U V : Fin q → H)
    (hgram : ∀ i j, C i j = ⟪U i, V j⟫_ℂ) :
    ‖renormalizedVertexCumulant a C‖ ≤
      firstTreeMarkedMajorant a.blackVertex a.whiteVertex C U V := by
  have h := firstTreeExternalCoefficient_norm_le C a id id
    (renormalizedExternalVectors n) heven U V
    (by intro i j; exact hgram i j) (renormalizedExternalMonomial n)
  change ‖(monomialBasis n).coord (renormalizedExternalMonomial n)
      (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors id id
          (renormalizedExternalVectors n))))‖ ≤ _ at h
  simpa [renormalizedVertexCumulant, Module.Basis.coord_apply,
    torusFirstTreesExternalCoefficient_repr_norm] using h

/-- Bound every residual Gram product by the appropriate remaining Wick degree. -/
private theorem torusFirstTreesResidualGramWeight_le
    {H : Type} [NormedAddCommGroup H] {q r : ℕ}
    (U V : Fin q → H) (h : ContractionHistory q r) (R : ℝ)
    (hR : 0 ≤ R) (hU : ∀ i, ‖U i‖ ≤ R) (hV : ∀ i, ‖V i‖ ≤ R) :
    firstTreeResidualGramWeight U V h ≤ R ^ (2 * (q - r)) := by
  have hblack : (∏ i : Fin (q - r), ‖U (contractionResidualBlack h i)‖) ≤
      ∏ _i : Fin (q - r), R :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hU _)
  have hwhite : (∏ i : Fin (q - r), ‖V (contractionResidualWhite h i)‖) ≤
      ∏ _i : Fin (q - r), R :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hV _)
  calc
    firstTreeResidualGramWeight U V h ≤
        (∏ _i : Fin (q - r), R) * ∏ _i : Fin (q - r), R := by
          unfold firstTreeResidualGramWeight
          exact mul_le_mul hblack hwhite
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (Finset.prod_nonneg fun _ _ => hR)
    _ = R ^ (2 * (q - r)) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← pow_add]
          congr 1
          omega

/-- One signed BBF forest term before its absolute value is taken. The residual determinant
integral and the prescribed external coefficient are the ones in the actual cumulant formula. -/
@[expose] noncomputable def torusFirstTreesSignedForestAmplitude
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair (Fin s)))
    (h : ContractionHistory q S.toList.length) : ℂ :=
  (a.wickSign * (contractionHistorySign h : ℂ) *
    contractionCovarianceProduct C h *
    ∫ s' in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s' h).det) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

/-- Gram–Hadamard bounds each individual signed forest amplitude by its positive term. The whole
remaining determinant is controlled through the interpolated residual Gram matrix, while every
tree-line covariance remains the actual torus covariance entry. -/
theorem torusFirstTrees_signedForestAmplitude_le_gramMajorant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (U V : Fin q → H)
    (hgram : ∀ i j, C i j = ⟪U i, V j⟫_ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hU : ∀ i, ‖U i‖ ≤ R) (hV : ∀ i, ‖V i‖ ≤ R)
    (S : Finset (ForestPair (Fin s)))
    (h : ContractionHistory q S.toList.length) :
    ‖torusFirstTreesSignedForestAmplitude a C S h‖ ≤
      ‖contractionCovarianceProduct C h‖ * R ^ (2 * (q - S.toList.length)) := by
  have hC : C = (fun i j => ⟪U i, V j⟫_ℂ) := by
    ext i j
    exact hgram i j
  have hres := firstTreeResidualIntegral_le S a.blackVertex a.whiteVertex U V h
  have hresC :
      ‖∫ s' in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C s' h).det‖ ≤
        firstTreeResidualGramWeight U V h := by
    simpa [hC] using hres
  have hresR := hresC.trans
    (torusFirstTreesResidualGramWeight_le U V h R hR hU hV)
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hhistory : ‖(contractionHistorySign h : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign h)
  calc
    ‖torusFirstTreesSignedForestAmplitude a C S h‖ =
        ‖contractionCovarianceProduct C h‖ *
          ‖∫ s' in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S a.blackVertex a.whiteVertex C s' h).det‖ := by
          simp only [torusFirstTreesSignedForestAmplitude, norm_mul, hwick, hhistory,
            torusFirstTreesExternalCoefficient_norm, one_mul, mul_one]
    _ ≤ ‖contractionCovarianceProduct C h‖ *
          R ^ (2 * (q - S.toList.length)) :=
      mul_le_mul_of_nonneg_left hresR (norm_nonneg _)

/-- The coefficient of the actual Gaussian cumulant is the finite sum of the amplitudes above.
This is only a regrouping of `gaussianMarkedTreeCoefficient`; the signs and determinant factors
are unchanged. -/
private theorem torusFirstTrees_gaussianMarkedTreeCoefficient_eq_amplitudes
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) :
    gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n) C
        (renormalizedExternalMonomial n) =
      ∑ S ∈ wickSpanningTrees (V := Fin s),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          torusFirstTreesSignedForestAmplitude a C S h := by
  unfold gaussianMarkedTreeCoefficient torusFirstTreesSignedForestAmplitude
  simp only [Matrix.submatrix_id_id, map_smul, smul_eq_mul]

/-- Gram–Hadamard bounds the full coefficient of the signed forest sum by its positive
tree/history sum. This is the whole-determinant estimate for a selected occurrence tuple. -/
private theorem torusFirstTrees_gaussianMarkedTreeCoefficient_norm_le
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (U V : Fin q → H)
    (hgram : ∀ i j, C i j = ⟪U i, V j⟫_ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hU : ∀ i, ‖U i‖ ≤ R) (hV : ∀ i, ‖V i‖ ≤ R) :
    ‖gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n) C
        (renormalizedExternalMonomial n)‖ ≤
      ∑ S ∈ wickSpanningTrees (V := Fin s),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ‖contractionCovarianceProduct C h‖ * R ^ (2 * (q - S.toList.length)) := by
  rw [torusFirstTrees_gaussianMarkedTreeCoefficient_eq_amplitudes]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  exact torusFirstTrees_signedForestAmplitude_le_gramMajorant
    a C U V hgram R hR hU hV S h

/-- The finite-torus actual covariance contraction is bounded by its positive signed-BBF
majorant.  The Gram vectors are supplied internally by `torusFirstStep_torusGram_node D`.
-/
theorem torusFirstTrees_finiteTorus_BBF_majorant
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    ∃ C : ℝ, 0 < C ∧
      Summable (torusFirstTreesKernelWickMajorant a
        (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x) ∧
      ‖torusFirstTreesKernelContraction a
          (torusFirstTreesFastPairing D Γ τ position) K α x‖ ≤
        ∑' z, torusFirstTreesKernelWickMajorant a
          (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x z := by
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_torusGram_node D
  obtain ⟨A, B, hinner, hA₂, hB₂, _⟩ := hgram Γ τ hτ
  let U : L × X → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
    fun z => A (position z.2)
  let V : L × X → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
    fun z => B (position z.2)
  have hg (z z' : L × X) :
      torusFirstTreesFastPairing D Γ τ position z z' = ⟪U z, V z'⟫_ℂ := by
    exact hinner (position z'.2) (position z.2)
  have hU : ∀ z, ‖U z‖ ≤ Real.sqrt C := by
    intro z
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hA₂ (position z.2)
  have hV : ∀ z, ‖V z‖ ≤ Real.sqrt C := by
    intro z
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hB₂ (position z.2)
  have hpoint (z : Fin (q + q) → L × X) :
      ‖renormalizedVertexCumulant a
          (torusFirstTreesOccurrenceCovariance
            (torusFirstTreesFastPairing D Γ τ position) z)‖ ≤
        ∑ S ∈ wickSpanningTrees (V := Fin s),
          ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            ‖contractionCovarianceProduct
              (torusFirstTreesOccurrenceCovariance
                (torusFirstTreesFastPairing D Γ τ position) z) h‖ *
              (Real.sqrt C) ^ (2 * (q - S.toList.length)) := by
    let Uq : Fin q → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
      fun i => U (z (Fin.castAdd q i))
    let Vq : Fin q → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
      fun j => V (z (Fin.natAdd q j))
    have hCij (i j : Fin q) :
        torusFirstTreesOccurrenceCovariance
          (torusFirstTreesFastPairing D Γ τ position) z i j = ⟪Uq i, Vq j⟫_ℂ := by
      exact hg _ _
    have hmajor := torusFirstTreesVertexCumulant_le_gramMajorant a heven
      (torusFirstTreesOccurrenceCovariance
        (torusFirstTreesFastPairing D Γ τ position) z) Uq Vq hCij
    calc
      _ ≤ firstTreeMarkedMajorant a.blackVertex a.whiteVertex
          (torusFirstTreesOccurrenceCovariance
            (torusFirstTreesFastPairing D Γ τ position) z) Uq Vq := hmajor
      _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin s),
          ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            ‖contractionCovarianceProduct
              (torusFirstTreesOccurrenceCovariance
                (torusFirstTreesFastPairing D Γ τ position) z) h‖ *
              (Real.sqrt C) ^ (2 * (q - S.toList.length)) := by
            unfold firstTreeMarkedMajorant
            apply Finset.sum_le_sum
            intro S _
            apply Finset.sum_le_sum
            intro h _
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact torusFirstTreesResidualGramWeight_le Uq Vq h (Real.sqrt C)
              (Real.sqrt_nonneg C) (fun i => hU _) (fun i => hV _)
  let g : (L × X) → (L × X) → ℂ :=
    torusFirstTreesFastPairing D Γ τ position
  have hmajorSummable :
      Summable (torusFirstTreesKernelWickMajorant a g K (Real.sqrt C) α x) :=
    Summable.of_finite
  have hterms : ∀ z : Fin (q + q) → L × X,
      ‖torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
        renormalizedVertexCumulant a (torusFirstTreesOccurrenceCovariance g z)‖ ≤
      torusFirstTreesKernelWickMajorant a g K (Real.sqrt C) α x z := by
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hpoint z) (norm_nonneg _)
  have hsigned : Summable (fun z : Fin (q + q) → L × X =>
      ‖torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
        renormalizedVertexCumulant a (torusFirstTreesOccurrenceCovariance g z)‖) :=
    hmajorSummable.of_nonneg_of_le (fun _ => norm_nonneg _) hterms
  refine ⟨C, hC, hmajorSummable, ?_⟩
  unfold torusFirstTreesKernelContraction
  exact (norm_tsum_le_tsum_norm hsigned).trans (hsigned.tsum_le_tsum hterms hmajorSummable)

/-- The actual finite-torus multi-node connected cumulant is absolutely bounded by its positive
BBF term sum. The proof uses the signed forest identity first, then applies Gram–Hadamard to each
whole residual determinant term. -/
theorem torusFirstTrees_finiteTorus_actualCumulant_BBF_majorant
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    ∃ C : ℝ, 0 < C ∧
      Summable (torusFirstTreesKernelWickMajorant a
        (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x) ∧
      ‖torusFirstTreesActualPatternCumulantContraction a
          (torusFirstTreesFastPairing D Γ τ position) K α x‖ ≤
        ∑' z, torusFirstTreesKernelWickMajorant a
          (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x z := by
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_torusGram_node D
  obtain ⟨A, B, hinner, hA₂, hB₂, _⟩ := hgram Γ τ hτ
  let U : L × X → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
    fun z => A (position z.2)
  let V : L × X → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) :=
    fun z => B (position z.2)
  have hg (z z' : L × X) :
      torusFirstTreesFastPairing D Γ τ position z z' = ⟪U z, V z'⟫_ℂ := by
    exact hinner (position z'.2) (position z.2)
  have hU : ∀ z, ‖U z‖ ≤ Real.sqrt C := by
    intro z
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hA₂ (position z.2)
  have hV : ∀ z, ‖V z‖ ≤ Real.sqrt C := by
    intro z
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hB₂ (position z.2)
  let g : (L × X) → (L × X) → ℂ :=
    torusFirstTreesFastPairing D Γ τ position
  have hmajorSummable :
      Summable (torusFirstTreesKernelWickMajorant a g K (Real.sqrt C) α x) :=
    Summable.of_finite
  have hterms : ∀ z : Fin (q + q) → L × X,
      ‖torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
        gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
          (torusFirstTreesOccurrenceCovariance g z)
          (renormalizedExternalMonomial n)‖ ≤
      torusFirstTreesKernelWickMajorant a g K (Real.sqrt C) α x z := by
    intro z
    rw [norm_mul]
    have hcoef := torusFirstTrees_gaussianMarkedTreeCoefficient_norm_le a
      (torusFirstTreesOccurrenceCovariance g z)
      (fun i => U (z (Fin.castAdd q i)))
      (fun j => V (z (Fin.natAdd q j)))
      (fun i j => hg _ _)
      (Real.sqrt C) (Real.sqrt_nonneg C)
      (fun i => hU _) (fun j => hV _)
    exact mul_le_mul_of_nonneg_left hcoef (norm_nonneg _)
  have hforest := torusFirstTrees_finiteTorus_actualCumulant_signedForestIdentity
    D Γ τ position a heven K α x
  have hnormSummable : Summable (fun z : Fin (q + q) → L × X =>
      ‖torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
        gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
          (torusFirstTreesOccurrenceCovariance g z)
          (renormalizedExternalMonomial n)‖) :=
    hmajorSummable.of_nonneg_of_le (fun _ => norm_nonneg _) hterms
  refine ⟨C, hC, hmajorSummable, ?_⟩
  rw [hforest]
  exact (norm_tsum_le_tsum_norm hnormSummable).trans
    (hnormSummable.tsum_le_tsum hterms hmajorSummable)

/-! ## Statements

### Actual finite-torus connected cumulant identity

Lean statement, verbatim:

```lean
theorem torusFirstTrees_finiteTorus_actualCumulant_signedForestIdentity
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    torusFirstTreesActualPatternCumulantContraction a
        (torusFirstTreesFastPairing D Γ τ position) K α x =
      ∑' z : Fin (q + q) → L × X,
        torusFirstTreesInputProduct a K (torusFirstTreesOccurrences z α x) *
          gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
            (torusFirstTreesOccurrenceCovariance
              (torusFirstTreesFastPairing D Γ τ position) z)
            (renormalizedExternalMonomial n)
```

- Carrier and source hypotheses: `L` and `X` are finite, and `Fin s` is nonempty; `a` is the
  complete occurrence-word family and `heven` is its source-evenness condition.
- Torus covariance: `D`, `Γ`, `τ`, and `position` occur in the actual shifted-grid fast pairing.
- Quantifier order: the torus/covariance data precede `a`, `heven`, `K`, `α`, and `x`, as in the
  source's fixed multi-node cumulant.
- Actual insertions: at each internal position tuple `z`, the argument at vertex `i` is the
  scalar `K i ...` times `a.insertion` in the actual finite Grassmann algebra. The theorem
  `torusFirstTrees_patternTerm_eq_scalar_occurrenceWord` supplies this form for each
  `rgInsertedPatternTerm`.
- External coefficient and labels: `α`, `x`, and the canonical external monomial are retained
  through coefficient extraction.
- Conclusion: the actual connected cumulant equals the signed finite BBF forest sum. The proof
  first pulls the vertex scalars through the truncated expectation by the compiled
  multilinearity theorem, then applies `renormalizedVertexCumulant_eq_forest` pointwise.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Termwise Gram majorant

Lean statement, verbatim: `torusFirstTrees_signedForestAmplitude_le_gramMajorant` above.

- Gram vectors: `hgram` identifies every actual covariance entry with `⟪U i, V j⟫`; `hU` and
  `hV` bound each occurrence vector by `R`.
- Forest term: `S` and `h` are one actual spanning tree and one compatible distinct-occurrence
  contraction history.
- Conclusion: the norm of that signed forest amplitude is at most the actual contracted
  covariance norm times `R^(2 * remainingOccurrences)`. The residual determinant is controlled
  by Gram–Hadamard on the whole interpolated determinant.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Actual cumulant absolute bound

Lean statement, verbatim:

```lean
theorem torusFirstTrees_finiteTorus_actualCumulant_BBF_majorant
    {L X : Type} [Fintype L] [Fintype X]
    {s q n : ℕ} [Nonempty (Fin s)]
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (position : X → ℤ × ℤ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    ∃ C : ℝ, 0 < C ∧
      Summable (torusFirstTreesKernelWickMajorant a
        (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x) ∧
      ‖torusFirstTreesActualPatternCumulantContraction a
          (torusFirstTreesFastPairing D Γ τ position) K α x‖ ≤
        ∑' z, torusFirstTreesKernelWickMajorant a
          (torusFirstTreesFastPairing D Γ τ position) K (Real.sqrt C) α x z
```

- Finite carriers and activity: `L`, `X`, and the nonempty `Fin s` carrier are hypotheses;
  `K`, `α`, and `x` are quantified in the source order after the covariance data and `a/heven`.
- Unit twist: `hτ` states the source boundary character has unit modulus.
- Identity then bound: `torusFirstTrees_finiteTorus_actualCumulant_signedForestIdentity` rewrites
  the actual cumulant; Gram–Hadamard bounds each forest term, producing the displayed summable
  `torusFirstTreesKernelWickMajorant` and absolute-value conclusion.
- Quantitative input: the Gram constant is derived from `torusFirstStep_torusGram_node D`; no
  thin/fat activity rate is introduced by this finite comparison.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Finite-torus signed forest identity

Lean statement, verbatim: `torusFirstTrees_finiteTorus_signedForestIdentity` above.

- Torus covariance: `D`, `Γ`, `τ`, and `position` determine the actual shifted-grid fast
  covariance, including its black-row/white-column orientation.
- Occurrence family: `a` retains each complete ordered input word, and `heven` is the actual
  even-input condition needed for the source forest formula.
- Input kernels and external labels: `K`, `α`, and `x` are carried unchanged through the finite
  internal-position sum.
- Conclusion: the selected connected contraction equals its signed interpolated forest sum;
  finiteness of `L` and `X` makes the internal-position `tsum` finite.
- Forest identity: the proof applies `renormalizedVertexCumulant_eq_forest` pointwise.

### Torus Gram majorant

Lean statement, verbatim: `torusFirstTrees_finiteTorus_BBF_majorant` above.

- Gram representation: the actual twisted-grid vectors and their uniform norm bound are supplied
  by `torusFirstStep_torusGram_node D`.
- Majorant: `torusFirstTreesKernelWickMajorant` retains the actual tree covariance products and
  charges the residual determinant its whole remaining Gram degree.
- Conclusion: the finite kernel contraction is absolutely bounded by the positive finite BBF sum.
- The actual cumulant comparison is stated separately in
  `torusFirstTrees_finiteTorus_actualCumulant_BBF_majorant`; the rooted support-tree summation
  conditional on thin/fat activity inputs is in `TorusFirstTreesBulkLimitMajorant`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
