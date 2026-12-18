-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeFlavorGram
public import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-!
# Positive Wick majorant of the actual recursive vertex integrand

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every compatible field-selection history is retained;
only its residual determinant is replaced by its proved Gram bound. The
spanning propagators are the actual covariance entries. The constant is
chosen before every field degree, occurrence family and real position.
This is a finite-vertex estimate. Passing it through the distributional
child evaluations and their coupled Taylor operators is a further step,
not an assumption hidden in this majorant.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Positive finite forest sum with the actual contraction products,
all eligible field selections and the residual Gram degree. There is no
assigned amplitude-bound field (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedVertexWickMajorant
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (M : ℝ) : ℝ :=
  ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
    ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      ‖contractionCovarianceProduct C c‖ * M ^ (2 * (q - S.toList.length))

/-- The exterior extraction factor is kept explicit before any child
norm or field-degree sum is performed. It is determined solely by the
existing external-occurrence embedding. -/
@[expose] noncomputable def renormalizedExternalExtractionCost (n : ℕ) : ℝ :=
  ‖(monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))‖

/-- The ACTUAL cumulant admits the positive forest majorant for every
real position tuple. All field-label multiplicities, eligible histories,
and uncontracted Gram degrees are retained. No contracted-scalar bound
or conclusion-shaped premise is used (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertexCumulant_wick_majorant
    (history : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (heven : ∀ i, Even (a.words i).length) (black white : Fin q → Fin 2)
      (x : RenormalizedPositions (q + q + n)),
      ‖renormalizedVertexCumulant a (renormalizedVertexCovariance history h black white x)‖ ≤
        renormalizedVertexWickMajorant a (renormalizedVertexCovariance history h black white x)
          (C * Real.sqrt (infraredScale (history.shellData h) h)) *
            renormalizedExternalExtractionCost n := by
  obtain ⟨C, hC, hg⟩ := renormalizedVertexCovariance_gram history h
  refine ⟨C, hC, ?_⟩
  intro s q n a heven black white x
  obtain ⟨U, W, hi, hU, hW⟩ := hg black white x
  have hb := firstTreeExternalCoefficient_norm_le
    (renormalizedVertexCovariance history h black white x) a id id
    (renormalizedExternalVectors n) heven U W
    (fun i j => congrFun (congrFun hi i) j) (renormalizedExternalMonomial n)
  change ‖renormalizedVertexCumulant a (renormalizedVertexCovariance history h black white x)‖ ≤
    firstTreeMarkedMajorant a.blackVertex a.whiteVertex
      ((renormalizedVertexCovariance history h black white x).submatrix id id) U W *
        renormalizedExternalExtractionCost n at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold firstTreeMarkedMajorant renormalizedVertexWickMajorant
  apply Finset.sum_le_sum
  intro S _
  apply Finset.sum_le_sum
  intro c _
  simp only [Matrix.submatrix_id_id]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hn : 0 ≤ C * Real.sqrt (infraredScale (history.shellData h) h) := by positivity
  have hp (A : Fin q → RenormalizedFlavorL2 (history.shellData h) h)
      (hA : ∀ i, ‖A i‖ ≤ C * Real.sqrt (infraredScale (history.shellData h) h))
      (idx : Fin (q - S.toList.length) → Fin q) :
      (∏ i, ‖A (idx i)‖) ≤
        (C * Real.sqrt (infraredScale (history.shellData h) h)) ^ (q - S.toList.length) := by
    calc
      _ ≤ ∏ _i : Fin (q - S.toList.length),
          C * Real.sqrt (infraredScale (history.shellData h) h) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _)
      _ = _ := by simp
  exact (mul_le_mul (hp U hU _) (hp W hW _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg hn _)).trans_eq
      (by rw [← pow_add]; congr 1; omega)

/-- Child factorials and normalization are retained in the actual finite
vertex-test comparison. This does not replace tensor evaluation of
children by a product of scalar child amplitudes (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertexCumulant_normalized_majorant
    (history : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (heven : ∀ i, Even (a.words i).length) (black white : Fin q → Fin 2)
      (x : RenormalizedPositions (q + q + n)) (test : ℂ),
      ‖(history.normalizationRatio h)⁻¹ ^ (n / 2) *
        (Nat.factorial (s + 1) : ℂ)⁻¹ *
        (renormalizedVertexCumulant a (renormalizedVertexCovariance history h black white x) * test)‖ ≤
      ‖(history.normalizationRatio h)⁻¹‖ ^ (n / 2) * (Nat.factorial (s + 1) : ℝ)⁻¹ *
        (renormalizedVertexWickMajorant a (renormalizedVertexCovariance history h black white x)
          (C * Real.sqrt (infraredScale (history.shellData h) h)) *
            renormalizedExternalExtractionCost n * ‖test‖) := by
  obtain ⟨C, hC, hb⟩ := renormalizedVertexCumulant_wick_majorant history h
  refine ⟨C, hC, ?_⟩
  intro s q n a heven black white x test
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb a heven black white x) (norm_nonneg test))
    (by positivity)

end TiltedIsing.Impl.RG
