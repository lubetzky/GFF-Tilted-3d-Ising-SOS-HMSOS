-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchReduction
import Mathlib.Tactic

/-! # Gram vectors for the actual surviving patch matrix

See the proof of Proposition 5.5 [`prop:fat_pattern`]. The row vectors below are constructed directly from
the retained honeycomb neighbors, including the coordinate reflection
in the frozen inverse kernel.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

theorem selectedPatch_inverse_fourier (w : LiquidHoneycombWeights) (x y : HexCoord) :
    planeInverseKernel w x y =
      freeGreenKernel w (selectedPatchFourierCoord x - selectedPatchFourierCoord y) := by
  unfold planeInverseKernel selectedPatchFourierCoord
  congr 1
  ext <;> simp <;> ring

/-- Directions retained in a selected patch row. -/
@[expose] noncomputable def selectedPatchDirections {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n) : Finset (Fin 3) :=
  Finset.univ.filter fun r => ∃ j : Fin n,
    S.patch j = S.patch i ∧ S.white j = honeycombNeighborCoord (S.black i) r

theorem selectedPatch_edgeWeight_bounds (w : LiquidHoneycombWeights)
    (x : HexCoord) (r : Fin 3) :
    0 ≤ planeEdgeWeight w x (honeycombNeighborCoord x r) ∧
      planeEdgeWeight w x (honeycombNeighborCoord x r) ≤ 1 := by
  rw [planeEdgeWeight_neighbor]
  have ha := (fatPatternSymbolWeight_bounds w 0)
  have hb := (fatPatternSymbolWeight_bounds w 1)
  have hc := (fatPatternSymbolWeight_bounds w 2)
  fin_cases r <;> simpa [planeOrientationWeight, fatPatternSymbolWeight] using (by assumption)

/-- Every row of the actual product has the source Gram bounds. The
complement row is unchanged; every patch row is a sum of at most three
actual neighbor vectors with coefficients in `[0,1]`. -/
theorem selectedPatchProduct_gram {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    ∃ A B : Fin n → Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ i j, (selectedPatchMatrix S w * selectedPatchGreenMatrix S w) i j =
        ⟪A i, B j⟫_ℂ) ∧
      (∀ i, ‖A i‖ ≤ 3 * Real.sqrt (fatPatternGramConstant w)) ∧
      (∀ j, ‖B j‖ = Real.sqrt (fatPatternGramConstant w)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := fatPatternFreeGreen_gram w
  let A : Fin n → Lp ℂ 2 fatPatternMomentumMeasure := fun i =>
    if S.patch i = none then a (selectedPatchFourierCoord (S.white i))
    else ∑ r ∈ selectedPatchDirections S i,
      (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) •
        a (selectedPatchFourierCoord (honeycombNeighborCoord (S.black i) r))
  have hna (x) : ‖a x‖ = Real.sqrt (fatPatternGramConstant w) := by
    rw [← ha x, Real.sqrt_sq (norm_nonneg _)]
  have hnb (x) : ‖b x‖ = Real.sqrt (fatPatternGramConstant w) := by
    rw [← hb x, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨A, fun j => b (selectedPatchFourierCoord (S.black j)), ?_, ?_, fun j => hnb _⟩
  · intro i j
    by_cases hi : S.patch i = none
    · rw [selectedPatchMatrix_mul_complement S w i j hi]
      simpa [A, hi, selectedPatch_inverse_fourier] using
        hab (selectedPatchFourierCoord (S.white i)) (selectedPatchFourierCoord (S.black j))
    · rw [selectedPatchMatrix_mul_row S w i j hi]
      simp only [A, hi, ↓reduceIte, sum_inner, inner_smul_left,
        Complex.conj_ofReal, ← hab, ← selectedPatch_inverse_fourier]
      simp [selectedPatchDirections, Finset.sum_filter]
  · intro i
    by_cases hi : S.patch i = none
    · simp only [A, hi, ↓reduceIte, hna]
      nlinarith [Real.sqrt_nonneg (fatPatternGramConstant w)]
    · simp only [A, hi, ↓reduceIte]
      calc
        _ ≤ ∑ r ∈ selectedPatchDirections S i,
            ‖(planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) •
              a (selectedPatchFourierCoord (honeycombNeighborCoord (S.black i) r))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ selectedPatchDirections S i, Real.sqrt (fatPatternGramConstant w) := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (selectedPatch_edgeWeight_bounds w _ r).1, hna]
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
            (selectedPatch_edgeWeight_bounds w _ r).2
        _ ≤ 3 * Real.sqrt (fatPatternGramConstant w) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hs : (selectedPatchDirections S i).card ≤ 3 := by
            simpa using (selectedPatchDirections S i).card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.sqrt_nonneg _)

/-- The exact surviving determinant is bounded by `C₁` to the number
of surviving rows. This includes a zero-dimensional residual minor. -/
theorem selectedPatchResidual_det_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    ‖(selectedPatchResidualMatrix S w).det‖ ≤
      max 1 (3 * fatPatternGramConstant w) ^ Fintype.card S.Residual := by
  classical
  obtain ⟨A, B, hinner, hA, hB⟩ := selectedPatchProduct_gram S w
  let e := (Fintype.equivFin S.Residual).symm
  have he := Matrix.det_submatrix_equiv_self e (selectedPatchResidualMatrix S w)
  rw [← he]
  have hm : (selectedPatchResidualMatrix S w).submatrix e e =
      Matrix.of (fun i j => ⟪A (e i).val, B (e j).val⟫_ℂ) := by
    ext i j
    exact hinner _ _
  rw [hm]
  calc
    _ ≤ (∏ i, ‖A (e i).val‖) * ∏ j, ‖B (e j).val‖ := fatPatternGramHadamard _ _
    _ ≤ (∏ _i : Fin (Fintype.card S.Residual), 3 * Real.sqrt (fatPatternGramConstant w)) *
        ∏ _j : Fin (Fintype.card S.Residual), Real.sqrt (fatPatternGramConstant w) := by
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _)
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (hB _).le)
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      · positivity
    _ = (3 * fatPatternGramConstant w) ^ Fintype.card S.Residual := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
      congr 1
      rw [mul_assoc, Real.mul_self_sqrt (fatPatternGramConstant_nonneg w)]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (fatPatternGramConstant_nonneg w)) (le_max_right _ _) _

/-- Fractional-size consequence once the geometric coverage estimate is
available. The size estimate is explicit; it is not part of the carrier. -/
theorem selectedPatchResidual_det_le_of_size {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (η : ℝ)
    (hsize : (Fintype.card S.Residual : ℝ) ≤ η * n) :
    ‖(selectedPatchResidualMatrix S w).det‖ ≤
      (max 1 (3 * fatPatternGramConstant w)) ^ (η * n) := by
  calc
    _ ≤ max 1 (3 * fatPatternGramConstant w) ^ Fintype.card S.Residual :=
      selectedPatchResidual_det_le S w
    _ = max 1 (3 * fatPatternGramConstant w) ^ (Fintype.card S.Residual : ℝ) := by
      rw [Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hsize

end TiltedIsing.Impl.RG
