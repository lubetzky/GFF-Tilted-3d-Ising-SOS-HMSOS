-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardPartitionMajorant
import Mathlib.Tactic

/-! # Absolute majorant of the two marked scale-zero series -/

public section

open PowerSeries

namespace TiltedIsing.Impl.RG

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

/-- The weighted sum of coordinate norms is submultiplicative up to the
fixed multiplication constant in the chosen finite basis. -/
theorem basisCoordNorm_tsum_coeff_mul_le_of_summable
    (b : Module.Basis ι ℂ A) (S T : PowerSeries A) (t : ℝ) (ht : 0 ≤ t)
    (hS : Summable fun r => basisCoordNorm b (coeff r S)*t^r)
    (hT : Summable fun r => basisCoordNorm b (coeff r T)*t^r) :
    Summable (fun r => basisCoordNorm b (coeff r (S*T))*t^r) ∧
      (∑' r, basisCoordNorm b (coeff r (S*T))*t^r) ≤
        basisMulConst b *
          (∑' r, basisCoordNorm b (coeff r S)*t^r) *
          (∑' r, basisCoordNorm b (coeff r T)*t^r) := by
  let f (r : ℕ) := basisCoordNorm b (coeff r S)*t^r
  let g (r : ℕ) := basisCoordNorm b (coeff r T)*t^r
  let D := basisMulConst b
  let c (r : ℕ) := ∑ a ∈ Finset.HasAntidiagonal.antidiagonal r, f a.1*g a.2
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (basisCoordNorm_nonneg b _) (pow_nonneg ht _)
  have hg (r : ℕ) : 0 ≤ g r := mul_nonneg (basisCoordNorm_nonneg b _) (pow_nonneg ht _)
  have Hf : Summable (fun r => ‖f r‖) := by
    simpa only [Real.norm_of_nonneg (hf _)] using hS
  have Hg : Summable (fun r => ‖g r‖) := by
    simpa only [Real.norm_of_nonneg (hg _)] using hT
  have hM : Summable c := (summable_norm_sum_mul_antidiagonal_of_summable_norm Hf Hg).of_norm
  have hle (r : ℕ) : basisCoordNorm b (coeff r (S*T))*t^r ≤ D*c r := by
    dsimp only [c]
    rw [coeff_mul, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (basisCoordNorm_sum_le b _ _) (pow_nonneg ht _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    calc
      _ ≤ (D*basisCoordNorm b (coeff a.1 S)*basisCoordNorm b (coeff a.2 T))*t^r :=
        mul_le_mul_of_nonneg_right (basisCoordNorm_mul_le b _ _) (pow_nonneg ht _)
      _ = D*(f a.1*g a.2) := by
        dsimp only [f, g]
        rw [← he, pow_add]
        ring
  have hs := Summable.of_nonneg_of_le
    (fun r => mul_nonneg (basisCoordNorm_nonneg b _) (pow_nonneg ht r)) hle (hM.mul_left D)
  refine ⟨hs, (hs.tsum_le_tsum hle (hM.mul_left D)).trans_eq ?_⟩
  rw [tsum_mul_left, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm Hf Hg, mul_assoc]

/-- A bound on the four weighted series of the marked product controls
every finite truncation after taking any fixed linear expectation.
The two once-marked series enter only through their product. -/
theorem norm_sum_twoSourceSeries_le_of_massBounds
    (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ) (W U₁ U₂ U₁₂ : PowerSeries A)
    (t B B₁ B₂ B₁₂ : ℝ) (ht : 0 ≤ t)
    (hW : Summable (fun r => basisCoordNorm b (coeff r W)*t^r) ∧
      (∑' r, basisCoordNorm b (coeff r W)*t^r) ≤ B)
    (h₁ : Summable (fun r => basisCoordNorm b (coeff r U₁)*t^r) ∧
      (∑' r, basisCoordNorm b (coeff r U₁)*t^r) ≤ B₁)
    (h₂ : Summable (fun r => basisCoordNorm b (coeff r U₂)*t^r) ∧
      (∑' r, basisCoordNorm b (coeff r U₂)*t^r) ≤ B₂)
    (h₁₂ : Summable (fun r => basisCoordNorm b (coeff r U₁₂)*t^r) ∧
      (∑' r, basisCoordNorm b (coeff r U₁₂)*t^r) ≤ B₁₂)
    (m : ℕ) (x : ℂ) (hx : ‖x‖ ≤ t) :
    ‖∑ r ∈ Finset.range m, E (coeff r (W*(U₁₂+U₁*U₂)))*x^r‖ ≤
      (∑ i, ‖E (b i)‖)*basisMulConst b*B*(B₁₂+basisMulConst b*B₁*B₂) := by
  let D := basisMulConst b
  let a (F : PowerSeries A) (r : ℕ) := basisCoordNorm b (coeff r F)*t^r
  let K := ∑ i, ‖E (b i)‖
  let U := U₁₂+U₁*U₂
  have hpos (F : PowerSeries A) (r : ℕ) : 0 ≤ a F r :=
    mul_nonneg (basisCoordNorm_nonneg b _) (pow_nonneg ht r)
  have hsum0 (F : PowerSeries A) : 0 ≤ ∑' r, a F r := tsum_nonneg (hpos F)
  have hD : 0 ≤ D := basisMulConst_nonneg b
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB₁ := (hsum0 U₁).trans h₁.2
  have hB₂ := (hsum0 U₂).trans h₂.2
  obtain ⟨hprod, hp⟩ := basisCoordNorm_tsum_coeff_mul_le_of_summable b U₁ U₂ t ht h₁.1 h₂.1
  have hle (r : ℕ) : a U r ≤ a U₁₂ r + a (U₁*U₂) r := by
    unfold a U
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (basisCoordNorm_add_le b _ _) (pow_nonneg ht _)
  have hU : Summable (a U) :=
    Summable.of_nonneg_of_le (hpos U) hle (h₁₂.1.add hprod)
  have hsumU : (∑' r, a U r) ≤ B₁₂+D*B₁*B₂ := by
    refine (hU.tsum_le_tsum hle (h₁₂.1.add hprod)).trans ?_
    rw [Summable.tsum_add h₁₂.1 hprod]
    exact add_le_add h₁₂.2 (hp.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h₁.2 hD) h₂.2 (hsum0 U₂) (mul_nonneg hD hB₁)))
  obtain ⟨hWU, hsumWU⟩ := basisCoordNorm_tsum_coeff_mul_le_of_summable b W U t ht hW.1 hU
  have hsum : (∑' r, a (W*U) r) ≤ D*B*(B₁₂+D*B₁*B₂) :=
    hsumWU.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW.2 hD) hsumU (hsum0 U)
      (mul_nonneg hD ((hsum0 W).trans hW.2)))
  calc
    _ ≤ ∑ r ∈ Finset.range m, ‖E (coeff r (W*U)) * x^r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range m, K*a (W*U) r := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [norm_mul, norm_pow, ← mul_assoc]
      exact mul_le_mul (norm_linearMap_le_basisCoordNorm b E _) (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (by positivity) (mul_nonneg hK (basisCoordNorm_nonneg b _))
    _ ≤ K*(∑' r, a (W*U) r) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hWU.sum_le_tsum _ (fun r _ => hpos _ r)) hK
    _ ≤ _ := by rw [mul_assoc K, mul_assoc K]; exact mul_le_mul_of_nonneg_left hsum hK

end TiltedIsing.Impl.RG
