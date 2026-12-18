-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import Mathlib.Tactic

/-! # Dimensional and counting reserves for a fully contracted cumulant -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.RG

/-- The fully contracted price absorbs all field and derivative factors
in the input units. Every ordinary translation costs precisely one
inverse scale squared. -/
theorem stagedFullCumulant_engineering_le {r p : ℕ} (hr : 0 < r) (hp : p ≤ r)
    (f d : Fin (r+1) → ℕ) (hf : ∀ i, 2 ≤ f i) (he : ∀ i, Even (f i))
    (hd : ∀ i, d i ≤ 2 * f i)
    {B G R H Γ : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hΓ : 1 ≤ Γ)
    (hGΓ : G ≤ Γ) (hR : 0 < R) (hH : 16 * Real.sqrt Γ ≤ H) :
    let k := ∑ i, f i
    let D := ∑ i, d i
    (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
        ENNReal.ofReal ((B/R)^p * (G*R)^(k/2-p) * (2*R)^D) ≤
      ENNReal.ofReal ((r-1).factorial * B^p * (H * Real.sqrt R)^k * R^D / R^(2*p)) := by
  intro k D
  have hk : 2 * p ≤ k := by
    calc
      _ ≤ (r+1)*2 := by omega
      _ = ∑ _ : Fin (r+1), (2 : ℕ) := by simp
      _ ≤ k := Finset.sum_le_sum fun i _ => hf i
  have hEven : Even k := Finset.even_sum _ (fun i _ => he i)
  have hk2 : 2 * (k/2) = k := by obtain ⟨a, ha⟩ := hEven; omega
  have hp' : p ≤ k/2 := by omega
  have hD : D ≤ 2 * k := by
    exact (Finset.sum_le_sum (fun i _ => hd i)).trans_eq (Finset.mul_sum ..).symm
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hCount : (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) ≤
      (r-1).factorial * (4 : ℝ)^k := by
    have h := referenceUV_wickTree_assignments_four_vertex_reserve f (by omega)
    rw [Finset.prod_pow_eq_pow_sum, show r+1-2 = r-1 by omega] at h
    have h' : Nat.card (JetKernelOneStepAssignedWickTrees f) ≤ (r-1).factorial * 4^k := by
      refine le_trans ?_ h
      have hfour : 1 ≤ (4 : ℕ)^(r+1) := one_le_pow₀ (by decide)
      simpa only [one_mul] using Nat.mul_le_mul_right (Nat.card (JetKernelOneStepAssignedWickTrees f)) hfour
    exact_mod_cast h'
  have hGpow : G^(k/2-p) ≤ (Real.sqrt Γ)^k := by
    calc
      _ ≤ Γ^(k/2-p) := pow_le_pow_left₀ hG hGΓ _
      _ ≤ Γ^(k/2) := pow_le_pow_right₀ hΓ (Nat.sub_le ..)
      _ = (Real.sqrt Γ ^ 2) ^ (k/2) := by rw [Real.sq_sqrt hΓ₀]
      _ = _ := by rw [← pow_mul, hk2]
  have hDpow : (2 : ℝ)^D ≤ 4^k := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hD
  have hRpow : R^(k/2-p) * R^p = (Real.sqrt R)^k := by
    rw [← pow_add, Nat.sub_add_cancel hp']
    calc
      R^(k/2) = (Real.sqrt R ^ 2) ^ (k/2) := by rw [Real.sq_sqrt hR.le]
      _ = _ := by rw [← pow_mul, hk2]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) * G^(k/2-p) * 2^D) *
        (B^p * (Real.sqrt R)^k * R^D / R^(2*p)) := by
      rw [div_pow, mul_pow, mul_pow, pow_mul, pow_two, ← hRpow]
      field_simp
      rw [← pow_mul, Nat.mul_comm 2 p, pow_mul]
      ring
    _ ≤ ((r-1).factorial * 4^k * (Real.sqrt Γ)^k * 4^k) *
        (B^p * (Real.sqrt R)^k * R^D / R^(2*p)) := by
      gcongr
    _ = (r-1).factorial * B^p * ((16 * Real.sqrt Γ) * Real.sqrt R)^k * R^D / R^(2*p) := by
      rw [mul_pow, mul_pow, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]
      ring
    _ ≤ _ := by gcongr

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
