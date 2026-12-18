-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeCellTransport
import TiltedIsing.Impl.RG.UVFixedPeriodWeight
import TiltedIsing.Impl.RG.UVNativeWeightTransport
import Mathlib.Tactic

/-! # Joint mass under the signed UV cell transport at fixed period -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Signed cell transport costs the pullback of the spatial weight.
The same estimate applies to signed cutoff differences by additivity. -/
theorem tvV2_nativeCellMeasure_le {f m : ℕ} (D : AdaptedInfraredCutoffData)
    (c L dilation : ℝ) (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    tvV2 D c L univ (packet9UVNativeCellMeasure L dilation μ) ≤
      ∫⁻ x, weightV2 D c L (packet9UVNativeCellMap L dilation x) ∂μ.variation := by
  rw [tvV2, setLIntegral_univ, ← lintegral_map (measurable_weightV2 D c L _)
    (measurable_packet9UVNativeCellMap L dilation)]
  exact lintegral_mono' (variation_packet9UVNativeCellMeasure_le L dilation μ) le_rfl

/-- At fixed period, shrinking both occurrence fugacities by the same
explicit factor pays the spatial weight in the full joint sum. -/
theorem packet9UV_nativeCell_jointMass_le_fixedPeriod
    (D : AdaptedInfraredCutoffData) {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (dilation : ℝ)
    (a b γ : ℝ≥0∞)
    (μ : ∀ f m : ℕ, LabelsV2 f → (Fin m → ℤˣ) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let B := packet8UVTorusSize D L
    let R := ENNReal.ofReal (Real.exp (c * Real.sqrt B))
    (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, a ^ (f + 2) * b ^ m * γ ^ r *
      (∑ α, ∑ ω, tvV2 D c L univ
        (packet9UVNativeCellMeasure L dilation (μ (f + 2) m α ω r)))) ≤
    ENNReal.ofReal ((1 + B)^2) *
      (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, (a * R) ^ (f + 2) * (b * R) ^ m * γ ^ r *
        (∑ α, ∑ ω, (μ (f + 2) m α ω r).variation univ)) := by
  intro B R
  let C := ENNReal.ofReal ((1 + B)^2)
  have hweight {f m : ℕ} (z : RelV2 (f + m)) :
      weightV2 D c L z ≤ C * R ^ f * R ^ m := by
    refine (weightV2_le_fixedPeriod D hL hc z).trans_eq ?_
    have hexp : Real.exp (c * ((f + m : ℕ) : ℝ) * Real.sqrt B) =
        (Real.exp (c * Real.sqrt B)) ^ (f + m) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Real.exp_nonneg _), pow_add]
    simp [C, R, B, mul_assoc]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m =>
    ENNReal.tsum_le_tsum fun r => ?_
  rw [show C * ((a * R) ^ (f + 2) * (b * R) ^ m * γ ^ r *
        ∑ α, ∑ ω, (μ (f + 2) m α ω r).variation univ) =
      a ^ (f + 2) * b ^ m * γ ^ r *
        ((C * R ^ (f + 2) * R ^ m) * ∑ α, ∑ ω, (μ (f + 2) m α ω r).variation univ) by
    rw [mul_pow, mul_pow]
    ring]
  apply mul_le_mul' le_rfl
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun ω _ => ?_
  refine (tvV2_nativeCellMeasure_le D c L dilation (μ (f + 2) m α ω r)).trans ?_
  calc
    _ ≤ ∫⁻ _, C * R ^ (f + 2) * R ^ m ∂(μ (f + 2) m α ω r).variation :=
      lintegral_mono fun _ => hweight _
    _ = _ := lintegral_const _

end TiltedIsing.Impl.RG.Weak51
