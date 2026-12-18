-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Weighted mass of the principal section covariance coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Matrix

private noncomputable def sectionRowMass {I J : Type*} [Fintype J]
    (a : ℝ) (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (A : Matrix I J ℂ) (i : I) : ℝ :=
  ∑ j, firstIntegrationSpatialWeight a (x i - y j) * ‖A i j‖

private noncomputable def sectionColMass {I J : Type*} [Fintype I]
    (a : ℝ) (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (A : Matrix I J ℂ) (j : J) : ℝ :=
  ∑ i, firstIntegrationSpatialWeight a (x i - y j) * ‖A i j‖

private theorem sectionWeight_le_mul {a : ℝ} (ha : 0 ≤ a) (x y z : ℤ × ℤ) :
    firstIntegrationSpatialWeight a (x-z) ≤
      firstIntegrationSpatialWeight a (x-y) * firstIntegrationSpatialWeight a (y-z) := by
  simpa only [sub_add_sub_cancel] using firstIntegrationSpatialWeight_add_le a ha (x-y) (y-z)

private theorem weighted_mul_entry {I J K : Type*} [Fintype J]
    {a : ℝ} (ha : 0 ≤ a) (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (z : K → ℤ × ℤ)
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (i : I) (k : K) :
    firstIntegrationSpatialWeight a (x i-z k) * ‖(A * B) i k‖ ≤
      ∑ j, (firstIntegrationSpatialWeight a (x i-y j) * ‖A i j‖) *
        (firstIntegrationSpatialWeight a (y j-z k) * ‖B j k‖) := by
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (sectionWeight_le_mul ha (x i) (y j) (z k))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ac_rfl)

private theorem sectionRowMass_mul_le {I J K : Type*} [Fintype J] [Fintype K]
    {a R : ℝ} (ha : 0 ≤ a) (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (z : K → ℤ × ℤ)
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (hB : ∀ j, sectionRowMass a y z B j ≤ R) (i : I) :
    sectionRowMass a x z (A * B) i ≤ sectionRowMass a x y A i * R := by
  unfold sectionRowMass
  refine (Finset.sum_le_sum fun k _ => weighted_mul_entry ha x y z A B i k).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hB j) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))

private theorem sectionColMass_mul_le {I J K : Type*} [Fintype I] [Fintype J]
    {a L : ℝ} (ha : 0 ≤ a) (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (z : K → ℤ × ℤ)
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) (hA : ∀ j, sectionColMass a x y A j ≤ L) (k : K) :
    sectionColMass a x z (A * B) k ≤ L * sectionColMass a y z B k := by
  unfold sectionColMass
  refine (Finset.sum_le_sum fun i _ => weighted_mul_entry ha x y z A B i k).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA j) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))

private theorem sectionWeight_zero (a : ℝ) : firstIntegrationSpatialWeight a 0 = 1 := by
  simp [firstIntegrationSpatialWeight, momentumNorm]

private theorem sectionRowMass_pow_le {J : Type*} [Fintype J] [DecidableEq J]
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (y : J → ℤ × ℤ) (A : Matrix J J ℂ)
    (hA : ∀ j, sectionRowMass a y y A j ≤ q) (n : ℕ) (j : J) :
    sectionRowMass a y y (A ^ n) j ≤ q ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sectionRowMass, Finset.sum_eq_single j]
    · simp [sectionWeight_zero]
    · intro k _ hk
      simp [Matrix.one_apply, Ne.symm hk]
    · simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (sectionRowMass_mul_le ha y y y (A^n) A hA j).trans
      (mul_le_mul_of_nonneg_right ih hq)

private theorem sectionColMass_pow_le {J : Type*} [Fintype J] [DecidableEq J]
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (y : J → ℤ × ℤ) (A : Matrix J J ℂ)
    (hA : ∀ j, sectionColMass a y y A j ≤ q) (n : ℕ) (j : J) :
    sectionColMass a y y (A ^ n) j ≤ q ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sectionColMass, Finset.sum_eq_single j]
    · simp [sectionWeight_zero]
    · intro k _ hk
      simp [hk]
    · simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (sectionColMass_mul_le ha y y y A (A^n) hA j).trans
      (mul_le_mul_of_nonneg_left ih hq)

/-- Each principal correction coefficient carries both external waves,
the internal covariance, and the original section power. Multiplying the
weighted component budgets pays the entire row and column with the plane
distance between their external sites. All estimates are independent of
the cardinalities of the finite section and the external site index. -/
theorem uvPrincipalSectionPower_mass_le_of_factorMass
    {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]
    (x : I → ℤ × ℤ) (y : J → ℤ × ℤ) (z : K → ℤ × ℤ)
    (B : Matrix I J ℂ) (C N : Matrix J J ℂ) (W : Matrix J K ℂ)
    {a b c q w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hBr : ∀ i, (∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖B i j‖) ≤ b)
    (hBc : ∀ j, (∑ i, firstIntegrationSpatialWeight a (x i-y j) * ‖B i j‖) ≤ b)
    (hCr : ∀ i, (∑ j, firstIntegrationSpatialWeight a (y i-y j) * ‖C i j‖) ≤ c)
    (hCc : ∀ j, (∑ i, firstIntegrationSpatialWeight a (y i-y j) * ‖C i j‖) ≤ c)
    (hNr : ∀ i, (∑ j, firstIntegrationSpatialWeight a (y i-y j) * ‖N i j‖) ≤ q)
    (hNc : ∀ j, (∑ i, firstIntegrationSpatialWeight a (y i-y j) * ‖N i j‖) ≤ q)
    (hWr : ∀ j, (∑ k, firstIntegrationSpatialWeight a (y j-z k) * ‖W j k‖) ≤ w)
    (hWc : ∀ k, (∑ j, firstIntegrationSpatialWeight a (y j-z k) * ‖W j k‖) ≤ w)
    (n : ℕ) :
    let D := B * (C * N^n) * W
    (∀ i, (∑ k, firstIntegrationSpatialWeight a (x i-z k) * ‖D i k‖) ≤ b*c*w*q^n) ∧
      (∀ k, (∑ i, firstIntegrationSpatialWeight a (x i-z k) * ‖D i k‖) ≤ b*c*w*q^n) := by
  intro D
  have hr (i : J) : sectionRowMass a y y (C * N^n) i ≤ c * q^n :=
    (sectionRowMass_mul_le ha y y y C (N^n) (sectionRowMass_pow_le ha hq y N hNr n) i).trans
      (mul_le_mul_of_nonneg_right (hCr i) (pow_nonneg hq n))
  have hl (j : J) : sectionColMass a y y (C * N^n) j ≤ c * q^n :=
    (sectionColMass_mul_le ha y y y C (N^n) hCc j).trans
      (mul_le_mul_of_nonneg_left (sectionColMass_pow_le ha hq y N hNc n j) hc)
  constructor
  · intro i
    change sectionRowMass a x z D i ≤ _
    calc
      _ ≤ sectionRowMass a x y (B * (C * N^n)) i * w :=
        sectionRowMass_mul_le ha x y z _ W hWr i
      _ ≤ (sectionRowMass a x y B i * (c * q^n)) * w :=
        mul_le_mul_of_nonneg_right (sectionRowMass_mul_le ha x y y B _ hr i) hw
      _ ≤ (b * (c * q^n)) * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBr i) (by positivity)) hw
      _ = _ := by ring
  · intro k
    change sectionColMass a x z D k ≤ _
    have hL (j : J) : sectionColMass a x y (B * (C * N^n)) j ≤ b * (c * q^n) :=
      (sectionColMass_mul_le ha x y y B _ hBc j).trans (mul_le_mul_of_nonneg_left (hl j) hb)
    calc
      _ ≤ (b * (c * q^n)) * sectionColMass a y z W k := sectionColMass_mul_le ha x y z _ W hL k
      _ ≤ (b * (c * q^n)) * w := mul_le_mul_of_nonneg_left (hWc k) (by positivity)
      _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
