-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarAbsolute
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarCutoffBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # Interacting unsmoothed two-source cutoff estimate -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem trace_le_four
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ : ℝ) (γ T : ℝ≥0∞)
    (hT : (∑' r, γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h n p v κ) ≤ T) :
    (∑' r, γ^r*referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ) ≤ 64*T := by
  calc
    _ ≤ ∑' r, 64*(γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h n p v κ) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact (mul_le_mul' le_rfl (referenceUV_torusScalarTraceDifferenceOrderMass_le r L hL M h n p v hv κ)).trans_eq
        (by ac_rfl)
    _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hT

/-- The absolute interacting tested bound uses the actual four-source
norm and the smoothed quadratic norm. -/
theorem referenceUV_torusTestedScalarSeries_le_of_fourSourceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hn : h+(n:ℤ) ≤ M)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hpot : ∀ z, ‖v z‖ ≤ C)
    (K : ℝ≥0∞) (hK : ∀ z, ‖F z‖ₑ ≤ K) (κ : ℝ) (hκ : 0 ≤ κ)
    (γ B₀ T Y : ℝ≥0∞)
    (h₀ : referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL M h n 0 v F ≤ B₀)
    (hT : (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤ T)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hsmall : γ*64*Y ≤ 1/2) :
    (∑' r, γ^r*referenceUV_torusTestedScalarOrderMass r L hL M h n v F) ≤
      2*(B₀+γ*(576*ENNReal.ofReal C*K*T)) := by
  have he (r : ℕ) : referenceUV_torusFourSourceDifferenceOrderMass r L hL M h n 0 v κ =
      referenceUV_torusFourSourceOrderMass r L hL M h n v κ := by
    unfold referenceUV_torusFourSourceDifferenceOrderMass referenceUV_torusFourSourceOrderMass
    simp only [referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega : 2 ≤ r+4) L hL v hv,
      sub_zero]
  have hTrace := trace_le_four L hL M h n 0 v hv κ γ T (by simpa only [he] using hT)
  exact (referenceUV_torusTestedScalarSeries_le_of_traceMass L hL M h n hn
    v F hv hF hev C hC hpot K hK κ hκ γ B₀ (64*T) Y h₀ hTrace hY hsmall).trans_eq (by ring)

/-- The interacting unsmoothed two-source difference has the same
cutoff rate as its actual four-source input, provided the free
two-moment errors decay at least at that rate. -/
theorem referenceUV_torusTestedScalarDifferenceSeries_le_of_fourSourceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (hn : h+(n:ℤ) ≤ M) (hp : h+((n+p:ℕ):ℤ) ≤ M)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hpot : ∀ z, ‖v z‖ ≤ C)
    (K : ℝ≥0∞) (hK : ∀ z, ‖F z‖ₑ ≤ K) (κ : ℝ) (hκ : 0 ≤ κ)
    (γ B₀ B T Y A V D : ℝ≥0∞)
    (h₀ : referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL M h (n+p) n v F ≤ B₀*D)
    (hB : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
        referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤ B*D)
    (hT : (∑' r, γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h (n+p) n v κ) ≤ T*D)
    (hY : ∀ i ∈ ({n,n+p} : Finset ℕ),
      (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h i v hv κ) ≤ Y)
    (hA : (∑' r, γ^r*referenceUV_torusTestedScalarOrderMass r L hL M h n v F) ≤ A)
    (hV : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V)
    (hsmall : γ*128*Y ≤ 1/2) :
    (∑' r, γ^r*referenceUV_torusTestedScalarDifferenceOrderMass r L hL M h (n+p) n v F) ≤
      (2*(B₀+γ*(576*ENNReal.ofReal C*K*T+128*A*(4*B+γ*(576*ENNReal.ofReal C*V*T)))))*D := by
  have hy : γ*64*(Y+Y) ≤ 1/2 := by
    convert hsmall using 1 <;> ring
  have hy' : γ*64*Y ≤ 1/2 := (mul_le_mul' le_rfl (le_add_right le_rfl)).trans hy
  have hS := referenceUV_torusSmoothedScalarDifferenceSeries_le_of_fourSourceMass L hL M h n p hn hp
    v hv hev C hC hpot κ hκ γ (B*D) (T*D) Y Y hB hT (hY n (by simp)) (hY (n+p) (by simp)) hy
  dsimp only at hS
  have hδ : (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h (n+p) n v hv κ) ≤
      (2*(4*B+γ*(576*ENNReal.ofReal C*V*T)))*D := by
    refine hS.trans ((mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
      (mul_le_mul' (mul_le_mul' le_rfl hV) le_rfl)))).trans_eq ?_)
    ring
  have hTrace := trace_le_four L hL M h (n+p) n v hv κ γ (T*D) hT
  exact (referenceUV_torusTestedScalarDifferenceSeries_le_of_traceMass L hL M h (n+p) n hp hn
    v F hv hF hev C hC hpot K hK κ hκ γ (B₀*D) (64*(T*D)) Y A _ h₀ hTrace
    (hY (n+p) (by simp)) hA hδ hy').trans_eq (by ring)

end TiltedIsing.Impl.RG
