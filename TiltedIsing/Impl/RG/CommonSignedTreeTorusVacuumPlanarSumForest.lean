-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMinors
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Patch-transformed Gram bounds on the original forest cube -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Matrix MeasureTheory
open scoped InnerProductSpace TensorProduct ENNReal

private theorem vacuumPlanar_forest_mul_patch
    {I V : Type*} [Fintype I] (b w : I → V) (C A : Matrix I I ℂ)
    (f : V → V → ℂ) (hA : ∀ i j, w i ≠ w j → A i j = 0) :
    (Matrix.of (fun i j => f (b i) (w j) * C i j)) * A =
      Matrix.of (fun i j => f (b i) (w j) * (C * A) i j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : w l = w j
  · rw [hl, mul_assoc]
  · rw [hA l j hl, mul_zero, mul_zero, mul_zero]

/-- The full patch determinant may be moved through a residual Gram
estimate before integration. The patch is block diagonal by original
input vertex. The bound keeps the ordinary Gram norms and the costs of
the rows and columns removed by the actual contraction history. -/
theorem vacuumPlanar_residualIntegral_mul_patch_le_of_gram
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (C A : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length)
    (e f : Fin (q-S.toList.length) ⊕ Fin S.toList.length ≃ Fin q)
    (he : ∀ i, e (.inl i) = contractionResidualBlack h i)
    (hf : ∀ j, f (.inl j) = contractionResidualWhite h j)
    (hA : ∀ i j, w i ≠ w j → A i j = 0)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i, W j⟫_ℂ) :
    let d (i : Fin q) : EuclideanSpace ℂ (Fin S.toList.length) :=
      WithLp.toLp 2 fun l => if i = e (.inr l) then (1 : ℂ) else 0
    let a (j : Fin q) : EuclideanSpace ℂ (Fin S.toList.length) :=
      WithLp.toLp 2 fun l => A (f (.inr l)) j
    ‖outerResidualIntegral S b w h C‖ * ‖A.det‖ ≤
      (∏ i, Real.sqrt (‖U i‖ ^ 2 + ‖d i‖ ^ 2)) *
        ∏ j, Real.sqrt (‖W j‖ ^ 2 + ‖a j‖ ^ 2) := by
  intro d a
  let B := (∏ i, Real.sqrt (‖U i‖ ^ 2 + ‖d i‖ ^ 2)) *
    ∏ j, Real.sqrt (‖W j‖ ^ 2 + ‖a j‖ ^ 2)
  have hbound (t : S → ℝ) : ‖(wickResidualMatrix S b w C t h).det‖ * ‖A.det‖ ≤ B := by
    let G := forestEdgeSetGraph (fun x : ForestPair V => x.1.1) (fun x : ForestPair V => x.1.2) S
    let p := forestEdgeParameters (fun x : ForestPair V => x.1.1) (fun x : ForestPair V => x.1.2) S t
    let M : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of (fun i j => (forestInterpolation G p (b i) (w j) : ℂ) * C i j)
    obtain ⟨v, hinner, hnorm⟩ := forestInterpolation_tensor_gram (H := H) G p
    have hM (i j) :
        (M * A) i j = ⟪U i ⊗ₜ[ℂ] v (b i), W j ⊗ₜ[ℂ] v (w j)⟫_ℂ := by
      unfold M
      rw [vacuumPlanar_forest_mul_patch b w C A
        (fun i j => (forestInterpolation G p i j : ℂ)) hA, Matrix.of_apply, hGram, hinner, mul_comm]
    have hsub : M.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl) = wickResidualMatrix S b w C t h := by
      ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply, he, hf, M, Matrix.of_apply,
        wickResidualMatrix, G, p]
    have hb := vacuumPlanar_norm_det_minor_mul_patch_le_of_gram M A e f _ _ hM
    simpa only [hsub, hnorm, B, d, a] using hb
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let μ := volume.restrict cube
  have hμ : μ Set.univ = 1 := by simp [μ, cube, Real.volume_Icc_pi]
  let cubeFiniteMeasure : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  calc
    _ = ‖∫ t, (A.det) • (wickResidualMatrix S b w C t h).det ∂μ‖ := by
      rw [integral_smul, norm_smul, mul_comm]
      rfl
    _ ≤ _ := by
      have hn (t : S → ℝ) : ‖A.det • (wickResidualMatrix S b w C t h).det‖ ≤ B := by
        rw [norm_smul, mul_comm]
        exact hbound t
      have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hn)
      have hm : μ.real Set.univ = (1 : ℝ) := by
        rw [Measure.real, hμ, ENNReal.toReal_one]
      rw [hm, mul_one] at h
      exact h

end TiltedIsing.Impl.RG.Packet3

