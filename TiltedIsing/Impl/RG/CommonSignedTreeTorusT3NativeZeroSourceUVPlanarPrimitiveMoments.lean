-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveSummation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityExp
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Summation of finite planar correction moments at fixed primitive order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem nativeUVPlanarPrimitive_coeff_pow_norm_le
    {A : Type*} [NormedRing A] [NormOneClass A] (P : PowerSeries A)
    (k : ℕ) :
    ∀ r j : ℕ, j ≤ k →
      ‖coeff j (P^r)‖ ≤ (∑ i ∈ Finset.range (k+1), ‖coeff i P‖)^r := by
  let M := ∑ i ∈ Finset.range (k+1), ‖coeff i P‖
  intro r
  induction r with
  | zero =>
    intro j _
    by_cases hj : j = 0 <;> simp [hj, coeff_one]
  | succ r ih =>
    intro j hj
    rw [pow_succ, coeff_mul]
    calc
      _ ≤ ∑ p ∈ Finset.antidiagonal j, ‖coeff p.1 (P^r) * coeff p.2 P‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.antidiagonal j, M^r * ‖coeff p.2 P‖ := by
        apply Finset.sum_le_sum
        intro p hp
        have hadd := Finset.mem_antidiagonal.mp hp
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (ih p.1 (by omega)) (norm_nonneg _))
      _ = M^r * ∑ i ∈ Finset.range (j+1), ‖coeff i P‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun p _ => p.2)
        · intro p hp
          have hadd := Finset.mem_antidiagonal.mp hp
          exact Finset.mem_range.mpr (by omega)
        · intro p hp q hq h
          have h₁ := Finset.mem_antidiagonal.mp hp
          have h₂ := Finset.mem_antidiagonal.mp hq
          exact Prod.ext (by omega) h
        · intro i hi
          have hil := Finset.mem_range.mp hi
          exact ⟨(j-i,i), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
        · intros
          rfl
      _ ≤ M^(r+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => norm_nonneg _))
          (pow_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) _)

/-- At each primitive degree, the Gaussian moment series is absolutely
summable in the correction arity, even when the input has a compensator
at primitive degree zero. The bound uses the sum of the norms of the
primitive coefficients through the receiving degree. -/
theorem physicalT3_nativeUVPlanarPrimitiveMoments_norm_summable
    {A B : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : PowerSeries A) (E : A →L[ℂ] B) (k : ℕ) :
    Summable (fun r : ℕ => ‖((r.factorial : ℂ)⁻¹) • E (coeff k (P^r))‖) := by
  let M := ∑ i ∈ Finset.range (k+1), ‖coeff i P‖
  have hExp : Summable (fun r : ℕ => ‖E‖ * (M^r / (r.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial M).mul_left ‖E‖
  refine hExp.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  simp only [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((r.factorial : ℝ)⁻¹) * (‖E‖ * ‖coeff k (P^r)‖) :=
      mul_le_mul_of_nonneg_left (E.le_opNorm _) (by positivity)
    _ ≤ ((r.factorial : ℝ)⁻¹) * (‖E‖ * M^r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (nativeUVPlanarPrimitive_coeff_pow_norm_le P k r k le_rfl) (norm_nonneg _))
        (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- For a nilpotent input, resumming the correction moments at each
primitive order gives exactly the finite exponential followed by the
same shell moment. This keeps the degree-zero compensator in the sum. -/
theorem physicalT3_nativeUVPlanarPrimitiveMoments_hasSum_of_pow_eq_zero
    {A B : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup B] [Module ℂ B]
    [TopologicalSpace B] [T2Space B]
    (P : PowerSeries A) (E : A →ₗ[ℂ] B) {N : ℕ}
    (hP : P^N = 0) (k : ℕ) :
    HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) • E (coeff k (P^r)))
      (E (coeff k (∑ r ∈ Finset.range N, ((r.factorial : ℂ)⁻¹) • P^r))) := by
  rw [map_sum, map_sum]
  simp only [PowerSeries.coeff_smul, map_smul]
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  have hNr : N ≤ r := Nat.le_of_not_lt (fun h => hr (Finset.mem_range.mpr h))
  rw [pow_eq_zero_of_le hNr hP, map_zero, map_zero, smul_zero]

end TiltedIsing.Impl.RG.Packet3
