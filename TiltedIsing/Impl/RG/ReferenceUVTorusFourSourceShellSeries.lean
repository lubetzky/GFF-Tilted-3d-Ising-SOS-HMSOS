-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarOrderRecurrence
public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedScalarShell
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # Summing the actual four-source shell increments -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem four_source_scale_ratio (ρ : ℝ) (hρ : 0 < ρ) (h : ℤ) :
    (referenceUV_uvNormScale h * referenceUV_sourceFugacity ρ h ^ 4) *
      referenceUV_uvNormScale h = ENNReal.ofReal ρ ^ 4 := by
  let a : ℝ := (2 : ℝ)^h
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : (2 : ℝ)^(-2*h) = a⁻¹^2 := by
    rw [show -2*h = -(h*2) by ring, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]
  unfold referenceUV_sourceFugacity referenceUV_uvNormScale
  rw [hscale]
  have he : (a⁻¹^2 * (ρ*a)^4)*a⁻¹^2 = ρ^4 := by field_simp
  rw [← ENNReal.ofReal_pow (mul_nonneg hρ.le ha.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    he, ENNReal.ofReal_pow hρ.le]

/-- A normalized increment budget gives the four-source trace budget
by summing actual shell differences from the empty band. -/
theorem referenceUV_torusFourSourceSeries_le_of_shellBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ρ : ℝ) (hρ : 0 < ρ) (γ K : ℝ≥0∞) (lo hi : ℤ)
    (hinc : ∀ (k : ℤ) (m : ℕ), lo < k → k+(m : ℤ) = hi →
      referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ k) k (fun r (χ : Fin 4 → Bool) α =>
        referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+m) (.inr 1) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k m (.inr 1)) ≤
        ENNReal.ofReal ρ ^ 4 * K) :
    ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n : ℤ) = hi →
      (∑' r, γ^r * referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤
        referenceUV_uvNormScale h * K := by
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let W (n : ℕ) (h : ℤ) (r : ℕ) (χ : Fin 4 → Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr 1)
  let mass (μ : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation
  let T (n : ℕ) (h : ℤ) := ∑' r, γ^r * ∑ χ, mass (W n h r χ)
  change ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n : ℤ) = hi → T n h ≤ _
  have hm (u w : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) :
      mass u ≤ mass (u-w) + mass w := by
    have he : u = (u-w)+w := (sub_add_cancel u w).symm
    conv_lhs => rw [he]
    exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
      (lintegral_add_measure _ _ _)
  intro n
  induction n with
  | zero =>
    intro h _ _
    have he (r : ℕ) (χ : Fin 4 → Bool) : W 0 h r χ = 0 :=
      referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v hv χ α M h _
    simp [T, mass, he, VectorMeasure.variation_zero]
  | succ n ih =>
    intro h hh hM
    have hnext : h+1+(n : ℤ) = hi := by omega
    let D := ∑' r, γ^r * ∑ χ, mass (W (n+1) h r χ-W n (h+1) r χ)
    have hD : D ≤ referenceUV_uvNormScale (h+1) * K := by
      let k := h+1
      let a := referenceUV_uvNormScale k * referenceUV_sourceFugacity ρ k ^ 4
      have hak : a ≠ 0 := by unfold a referenceUV_uvNormScale referenceUV_sourceFugacity; positivity
      have haK : a ≠ ⊤ := by unfold a referenceUV_uvNormScale referenceUV_sourceFugacity; finiteness
      have hI := hinc k n (by dsimp [k]; omega) hnext
      have hI' : a * D ≤ ENNReal.ofReal ρ ^ 4 * K := by
        unfold referenceUV_uvScalarMass at hI
        have hα : (default : Fin 0 → Bool × Bool) = α := Subsingleton.elim _ _
        simp only [Fintype.sum_unique, hα, show k-1 = h by dsimp [k]; omega,
          Nat.add_comm 1 n] at hI
        have hEq : a*D = referenceUV_uvNormScale k * ∑' r, γ^r *
            referenceUV_sourceFugacity ρ k ^ 4 * ∑ χ, mass (W (n+1) h r χ-W n (h+1) r χ) := by
          unfold a D
          rw [mul_assoc, ← ENNReal.tsum_mul_left]
          apply congrArg (referenceUV_uvNormScale k * ·)
          apply tsum_congr
          intro r
          ac_rfl
        rw [hEq]
        exact hI
      have hRight : ENNReal.ofReal ρ ^ 4 * K = a * (referenceUV_uvNormScale k * K) := by
        rw [← four_source_scale_ratio ρ hρ k, mul_assoc]
      have H := mul_le_mul' (show a⁻¹ ≤ a⁻¹ from le_rfl) (hI'.trans_eq hRight)
      have hcancel (t : ℝ≥0∞) : a⁻¹ * (a*t) = t := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hak haK, one_mul]
      simpa only [hcancel] using H
    have hT : T (n+1) h ≤ D+T n (h+1) := by
      unfold T D
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => hm _ _)
    have hpow : referenceUV_uvNormScale h = 4 * referenceUV_uvNormScale (h+1) := by
      simpa only [add_sub_cancel_right] using referenceUV_uvNormScale_pred (h+1)
    calc
      _ ≤ (referenceUV_uvNormScale (h+1)*K) + referenceUV_uvNormScale (h+1)*K :=
        hT.trans (add_le_add hD (ih (h+1) (by omega) hnext))
      _ = 2 * (referenceUV_uvNormScale (h+1)*K) := (two_mul _).symm
      _ ≤ _ := by rw [hpow, mul_assoc]; exact mul_le_mul' (by norm_num) le_rfl

end TiltedIsing.Impl.RG
