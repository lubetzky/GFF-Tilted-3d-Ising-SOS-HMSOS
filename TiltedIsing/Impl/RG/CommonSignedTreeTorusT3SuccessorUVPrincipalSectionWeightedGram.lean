-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionPowerMass
import Mathlib.Tactic

/-! # Gram vectors from weighted masses on the principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix
open scoped InnerProductSpace

private theorem principalSpatialWeight_ge_one (a : ℝ) (ha : 0 ≤ a) (x : ℤ × ℤ) :
    1 ≤ firstIntegrationSpatialWeight a x := by
  unfold firstIntegrationSpatialWeight
  exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))

private theorem principalUnweightedRowMass_le_of_weighted
    {I J : Type*} [Fintype J]
    (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (A : Matrix I J ℂ)
    {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖A i j‖ ≤ b) :
    ∀ i, ∑ j, ‖A i j‖ ≤ b := by
  intro i
  calc
    _ = ∑ j, 1 * ‖A i j‖ := by simp
    _ ≤ ∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖A i j‖ :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (principalSpatialWeight_ge_one a ha _) (norm_nonneg _)
    _ ≤ b := h i

private theorem principalUnweightedColumnMass_le_of_weighted
    {I J : Type*} [Fintype I]
    (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (A : Matrix I J ℂ)
    {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, ∑ i, firstIntegrationSpatialWeight a (x i-y j) * ‖A i j‖ ≤ b) :
    ∀ j, ∑ i, ‖A i j‖ ≤ b := by
  intro j
  calc
    _ = ∑ i, 1 * ‖A i j‖ := by simp
    _ ≤ ∑ i, firstIntegrationSpatialWeight a (x i-y j) * ‖A i j‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (principalSpatialWeight_ge_one a ha _) (norm_nonneg _)
    _ ≤ b := h j

/-- Weighted row, insertion-column, and outgoing-column masses on a
principal section give the original Hilbert-space Gram representation
for each dressed correction coefficient. The factorization keeps the
two external waves, the section covariance, and every insertion power
on their original finite section. -/
theorem uvPrincipalSectionPower_weightedGram_of_factorMass
    {I J K H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (z : K → ℤ × ℤ)
    (B : Matrix I J ℂ) (C N : Matrix J J ℂ) (W : Matrix J K ℂ)
    (u v : J → H) (hC : ∀ i j, C i j = ⟪u i,v j⟫_ℂ)
    {a l r b q w : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hq : 0 ≤ q)
    (hu : ∀ j, ‖u j‖ ≤ l) (hv : ∀ j, ‖v j‖ ≤ r)
    (hBr : ∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖B i j‖ ≤ b)
    (hNc : ∀ j, ∑ i, firstIntegrationSpatialWeight a (y i-y j) * ‖N i j‖ ≤ q)
    (hWc : ∀ k, ∑ j, firstIntegrationSpatialWeight a (y j-z k) * ‖W j k‖ ≤ w)
    (n : ℕ) :
    ∃ U : I → H, ∃ V : K → H,
      (∀ i k, (B * (C * N^n) * W) i k = ⟪U i,V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ b*l) ∧ (∀ k, ‖V k‖ ≤ w*(r*q^n)) := by
  have hB := principalUnweightedRowMass_le_of_weighted x y B ha hBr
  have hN := principalUnweightedColumnMass_le_of_weighted y y N ha hNc
  have hW := principalUnweightedColumnMass_le_of_weighted y z W ha hWc
  exact uvPrincipalSectionPower_gram_of_columnMass B C N W u v hC hl hr hq hu hv hB hN hW n

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
