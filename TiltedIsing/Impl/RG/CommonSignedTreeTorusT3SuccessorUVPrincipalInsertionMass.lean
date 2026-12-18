-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Weighted mass of an onsite section insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Matrix

/-- If an insertion is onsite, its transpose times a covariance inherits
both plane-distance row and column mass bounds. This is the orientation
used by the principal section power `-(J.transpose * C)`. -/
theorem uvPrincipalInsertion_weightedMass_le_of_onsite
    {I : Type*} [Fintype I] (x : I → ℤ × ℤ) (J C : Matrix I I ℂ)
    {a q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hJrow : ∀ i, ∑ k, ‖J i k‖ ≤ q)
    (hJcol : ∀ i, ∑ k, ‖J k i‖ ≤ q)
    (hJsite : ∀ i k, J i k ≠ 0 → x i = x k)
    (hCrow : ∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-x j) * ‖C i j‖ ≤ c)
    (hCcol : ∀ j, ∑ i, firstIntegrationSpatialWeight a (x i-x j) * ‖C i j‖ ≤ c) :
    let N := -(J.transpose * C)
    (∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤ q*c) ∧
      (∀ j, ∑ i, firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤ q*c) := by
  classical
  let A := J.transpose
  let N := -(A * C)
  have hArow (i : I) : ∑ k, ‖A i k‖ ≤ q := by
    simpa only [A, transpose_apply] using hJcol i
  have hAcol (k : I) : ∑ i, ‖A i k‖ ≤ q := by
    simpa only [A, transpose_apply] using hJrow k
  have hAsite (i k : I) (h : A i k ≠ 0) : x i = x k :=
    (hJsite k i (by simpa only [A, transpose_apply] using h)).symm
  have hrow : ∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤ q*c := by
    intro i
    have hentry (j : I) :
        firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤
          ∑ k, ‖A i k‖ *
            (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) := by
      have hNnorm : ‖N i j‖ = ‖∑ k, A i k * C k j‖ := by
        simp [N, Matrix.mul_apply]
      rw [hNnorm]
      calc
        _ ≤ firstIntegrationSpatialWeight a (x i-x j) *
              (∑ k, ‖A i k * C k j‖) := by
                exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
        _ = firstIntegrationSpatialWeight a (x i-x j) *
              (∑ k, ‖A i k‖ * ‖C k j‖) := by simp only [norm_mul]
        _ = ∑ k, ‖A i k‖ *
              (firstIntegrationSpatialWeight a (x i-x j) * ‖C k j‖) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _
                ring
        _ = ∑ k, ‖A i k‖ *
              (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) := by
                apply Finset.sum_congr rfl
                intro k _
                by_cases hAk : A i k = 0
                · simp [hAk]
                · rw [hAsite i k hAk]
    calc
      _ ≤ ∑ j, ∑ k, ‖A i k‖ *
            (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) :=
        Finset.sum_le_sum fun j _ => hentry j
      _ = ∑ k, ‖A i k‖ *
            (∑ j, firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ ≤ ∑ k, ‖A i k‖ * c := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hCrow k) (norm_nonneg _)
      _ = (∑ k, ‖A i k‖) * c := by rw [Finset.sum_mul]
      _ ≤ q*c := mul_le_mul_of_nonneg_right (hArow i) hc
  have hcol : ∀ j, ∑ i, firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤ q*c := by
    intro j
    have hentry (i : I) :
        firstIntegrationSpatialWeight a (x i-x j) * ‖N i j‖ ≤
          ∑ k, (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) * ‖A i k‖ := by
      have hNnorm : ‖N i j‖ = ‖∑ k, A i k * C k j‖ := by
        simp [N, Matrix.mul_apply]
      rw [hNnorm]
      calc
        _ ≤ firstIntegrationSpatialWeight a (x i-x j) *
              (∑ k, ‖A i k * C k j‖) := by
                exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
        _ = firstIntegrationSpatialWeight a (x i-x j) *
              (∑ k, ‖A i k‖ * ‖C k j‖) := by simp only [norm_mul]
        _ = ∑ k, (firstIntegrationSpatialWeight a (x i-x j) * ‖C k j‖) * ‖A i k‖ := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _
                ring
        _ = ∑ k, (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) * ‖A i k‖ := by
                apply Finset.sum_congr rfl
                intro k _
                by_cases hAk : A i k = 0
                · simp [hAk]
                · rw [hAsite i k hAk]
    calc
      _ ≤ ∑ i, ∑ k, (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) * ‖A i k‖ :=
        Finset.sum_le_sum fun i _ => hentry i
      _ = ∑ k, (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) *
            (∑ i, ‖A i k‖) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ ≤ ∑ k, (firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) * q := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hAcol k)
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      _ = q * (∑ k, firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) := by
        calc
          _ = (∑ k, firstIntegrationSpatialWeight a (x k-x j) * ‖C k j‖) * q := by
            rw [Finset.sum_mul]
          _ = _ := by ring
      _ ≤ q*c := mul_le_mul_of_nonneg_left (hCcol j) hq
  constructor
  · intro i
    exact hrow i
  · intro j
    exact hcol j

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
