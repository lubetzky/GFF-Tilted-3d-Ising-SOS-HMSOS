-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
import Mathlib.Tactic

/-! # Paying the inverse divisor difference with the plane degree reserve -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- An incoming field conversion at width `24ρ/25` charges the difference
of the two small-disc divisors to the mass at width `ρ`. -/
theorem nativePositionPlane_divisorDifference_familyMass_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (κ ρ R : ℝ)
    (hρ : 0 ≤ ρ) (hR : 0 < R) (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : ‖x⁻¹‖ ≤ 201/200) (hy' : ‖y⁻¹‖ ≤ 201/200)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ((24/25 : ℝ)*ρ) R R dirs
      (fun i => (x⁻¹^(f i/2) - y⁻¹^(f i/2)) • U i) ≤
      ENNReal.ofReal (51*‖x-y‖) * nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
  let q : ℝ := (24/25)^2 * (201/200)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hGeom (n : ℕ) : n * q^n ≤ 50 := by
    calc
      _ = ∑ _ ∈ Finset.range n, q^n := by simp
      _ ≤ ∑ k ∈ Finset.range n, q^k :=
        Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one hq hq₁.le (Finset.mem_range.mp hk).le
      _ ≤ ∑' k : ℕ, q^k :=
        (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun k _ => pow_nonneg hq k)
      _ ≤ 50 := by rw [tsum_geometric_of_lt_one hq hq₁]; norm_num [q]
  unfold nativeJetPlaneFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let Q := ∫⁻ p, referencePlanar_steinerWeight κ (R • p) ∂(U i).variation
  let P := (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)+m) / R^2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let c := x⁻¹^(f i/2) - y⁻¹^(f i/2)
  have hPrice : ((24/25 : ℝ)*ρ)^(f i) * ‖c‖ ≤ 51*‖x-y‖ * ρ^(f i) := by
    have hBound := item5_norm_invPower_sub_le hx hy (by norm_num : 0 ≤ (201/200 : ℝ)) hx' hy' (f i/2)
    obtain ⟨n, hn⟩ := hf i
    have hd : f i / 2 = n := by omega
    dsimp only [c]
    rw [hd] at hBound ⊢
    calc
      _ ≤ ((24/25 : ℝ)*ρ)^(f i) * (n * (201/200 : ℝ)^(n+1) * ‖x-y‖) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ = (n * q^n) * ((201/200 : ℝ)*‖x-y‖ * ρ^(f i)) := by
        simp only [hn, q, mul_pow, ← two_mul n, pow_mul, pow_succ (201/200 : ℝ)]
        ring
      _ ≤ 50 * ((201/200 : ℝ)*‖x-y‖ * ρ^(f i)) :=
        mul_le_mul_of_nonneg_right (hGeom n) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ ‖x-y‖ * ρ^(f i) by positivity]
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  change ENNReal.ofReal (((24/25 : ℝ)*ρ)^(f i) * (Real.sqrt R)^(f i) *
    R^(ordinaryJetOrder (dirs i)+m) / R^2) * (‖c‖ₑ * Q) ≤ _
  change _ ≤ ENNReal.ofReal (51*‖x-y‖) *
    (ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)+m) / R^2) * Q)
  rw [← ofReal_norm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  convert mul_le_mul_of_nonneg_right hPrice hP using 1 <;> dsimp only [P] <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
