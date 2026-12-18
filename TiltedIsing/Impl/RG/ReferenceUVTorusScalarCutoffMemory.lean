-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarCutoffBudget
import Mathlib.Tactic

/-! # The geometric cutoff memory in the scalar comparison -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Higher-scale errors seen from the current scale have a factor
one quarter for each additional scale. -/
@[expose] noncomputable def referenceUV_uvCutoffMemory (n : ℕ) (h : ℤ) (Δ : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, (1/4 : ℝ≥0∞)^k*Δ (h+(k : ℤ)+1)

theorem referenceUV_uvCutoffMemory_succ (n : ℕ) (h : ℤ) (Δ : ℤ → ℝ≥0∞) :
    referenceUV_uvCutoffMemory (n+1) (h-1) Δ =
      Δ h + (1/4 : ℝ≥0∞)*referenceUV_uvCutoffMemory n h Δ := by
  unfold referenceUV_uvCutoffMemory
  rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum]
  have h0 : h-1+((0 : ℕ) : ℤ)+1 = h := by omega
  rw [h0, add_comm]
  apply congrArg (Δ h + ·)
  apply Finset.sum_congr rfl
  intro k _
  have he : h-1+((k+1 : ℕ) : ℤ)+1 = h+(k:ℤ)+1 := by omega
  rw [he, pow_succ' (1/4 : ℝ≥0∞), mul_assoc]

private theorem uvNormScale_le_cutoffPower (h : ℤ) (hh : 0 ≤ h) (k : ℕ) :
    referenceUV_uvNormScale (h+(k : ℤ)+1) ≤ (1/4 : ℝ≥0∞)^k := by
  have hp : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  unfold referenceUV_uvNormScale
  rw [hp, ← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h₀ : (-2*(h+(k:ℤ)+1)) ≤ -2*(k:ℤ) := by omega
  calc
    _ ≤ (2 : ℝ)^(-2*(k:ℤ)) := zpow_le_zpow_right₀ (by norm_num) h₀
    _ = _ := by
      rw [zpow_mul, zpow_natCast]
      norm_num

/-- The smoothed scalar cutoff comparison uses the free-bubble
error and the geometric memory of the full fermion norm errors. -/
theorem referenceUV_torusSmoothedScalarDifferenceSeries_le_of_shellMemory
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ) (hh : 0 ≤ h)
    (hn : h+(n : ℤ) ≤ M) (hp : h+((n+p : ℕ) : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (γ B F A A' V : ℝ≥0∞) (hγ : γ ≤ 1) (Δ : ℤ → ℝ≥0∞)
    (hV : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V)
    (hFree : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
        referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤
          F*referenceUV_uvNormScale (h+(n:ℤ)))
    (hbase : (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M (h+(n:ℤ)) p v κ) ≤
      referenceUV_uvNormScale (h+(n:ℤ))*B)
    (hstep : ∀ k : ℤ, ∀ m : ℕ, h < k → k+(m : ℤ) = h+(n:ℤ) →
      referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ k) k (fun r (χ : Fin 4 → Bool) α =>
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+(m+p)) (.inr 1) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k (m+p) (.inr 1)) -
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+m) (.inr 1) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k m (.inr 1))) ≤ Δ k)
    (hA : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ A)
    (hA' : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h (n+p) v hv κ) ≤ A')
    (hsmall : γ*64*(A+A') ≤ 1/2) :
    let X := referenceUV_uvNormScale (h+(n:ℤ))+referenceUV_uvCutoffMemory n h Δ
    let K := 8*F+1152*ENNReal.ofReal C*V*(B+ENNReal.ofReal (ρ⁻¹^4))
    (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h (n+p) n v hv κ) ≤ K*X := by
  intro X K
  let τ := referenceUV_uvNormScale (h+(n:ℤ))
  let A₀ := referenceUV_uvCutoffMemory n h Δ
  let b := ENNReal.ofReal (ρ⁻¹^4)
  let V₀ := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
  have hMem : (∑ k ∈ Finset.range n, referenceUV_uvNormScale (h+(k:ℤ)+1)*Δ (h+(k:ℤ)+1)) ≤ A₀ :=
    Finset.sum_le_sum fun k _ => mul_le_mul' (uvNormScale_le_cutoffPower h hh k) le_rfl
  have h₄ := referenceUV_torusFourSourceDifferenceSeries_le_of_shellHistory L hL M h (h+(n:ℤ))
    p v hv κ ρ hρ γ B Δ hbase hstep n h le_rfl rfl
  have h₄' : (∑' r, γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h (n+p) n v κ) ≤
      (B+b)*X := by
    calc
      _ ≤ τ*B+b*A₀ := h₄.trans (add_le_add le_rfl (mul_le_mul' le_rfl hMem))
      _ ≤ X*B+b*X := add_le_add (mul_le_mul' (le_add_right le_rfl) le_rfl)
        (mul_le_mul' le_rfl (le_add_left le_rfl))
      _ = _ := by ring
  have H := referenceUV_torusSmoothedScalarDifferenceSeries_le_of_fourSourceMass L hL M h n p hn hp
    v hv hev C hC hbound κ hκ γ (F*τ) ((B+b)*X) A A' hFree h₄' hA hA' hsmall
  calc
    _ ≤ 2*(4*(F*τ)+γ*(576*ENNReal.ofReal C*V₀*((B+b)*X))) := H
    _ ≤ 2*(4*(F*X)+1*(576*ENNReal.ofReal C*V*((B+b)*X))) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_add_right le_rfl)))
        (mul_le_mul' hγ (mul_le_mul' (mul_le_mul' le_rfl hV) le_rfl)))
    _ = _ := by change _ = (8*F+1152*ENNReal.ofReal C*V*(B+b))*X; ring

end TiltedIsing.Impl.RG
