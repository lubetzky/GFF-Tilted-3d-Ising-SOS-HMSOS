-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusAbsoluteBudgets
public import TiltedIsing.Impl.RG.ReferenceUVTorusCutoffRate
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import TiltedIsing.Impl.RG.ReferenceUVTorusBareQuarticEndpoint
import Mathlib.Tactic

/-! # Uniform shell and potential constants -/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace TiltedIsing.Impl.RG

private theorem uvScaleMoment (h : ℤ) (C : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal (C*((2 : ℝ)^h)⁻¹^2) = ENNReal.ofReal C*referenceUV_uvNormScale h := by
  rw [ENNReal.ofReal_mul hC]
  congr 1
  unfold referenceUV_uvNormScale
  congr 1
  rw [mul_comm (-2 : ℤ) h, zpow_mul, zpow_neg, inv_pow]; rfl

/-- The interaction product uses the same weighted potential mass
as the scalar convolution. Haar measure of the cell is unnormalized. -/
theorem referenceUV_torusPotentialEdgeBudget_eq
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z) :
    (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) =
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation := by
  let Q := referenceUV_toSquareTorus L
  let S := referenceUV_squareCellLift L
  let w := referenceUV_torusScalarEdgeWeight L κ
  have hv₀ : Integrable v volume := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hw : Measurable w := by
    unfold w referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    fun_prop
  rw [Measure.variation_withDensityᵥ hv₀, lintegral_withDensity_eq_lintegral_mul₀
    hv.measurable.enorm.aemeasurable hw.aemeasurable]
  have hQ : Continuous Q := ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)
  have h := (referenceUV_squareCellLift_preserving L).lintegral_comp
    (show Measurable (fun x : ℝ × ℝ => referenceUV_torusProductEdgeWeight L κ x*‖v (Q (-x))‖ₑ) by
      have he (x : ℝ × ℝ) : referenceUV_torusProductEdgeWeight L κ x = w (Q x) := by
        simp [w, Q, referenceUV_torusProductEdgeWeight, referenceUV_torusScalarEdgeWeight,
          referenceUV_steinerEdgeWeight, referenceUV_edgeWeight]
      simp only [he]
      exact (hw.comp hQ.measurable).mul ((hv.comp (hQ.comp continuous_neg)).measurable.enorm))
  rw [← h]
  apply lintegral_congr
  intro z
  have hz : Q (S z) = z := referenceUV_squareCellLift_quotient L z
  have hz' : Q (-S z) = -z := by
    rw [show Q (-S z) = -Q (S z) from rfl, hz]
  change referenceUV_torusProductEdgeWeight L κ (S z) * ‖v (Q (-S z))‖ₑ = ‖v z‖ₑ*w z
  have hW : referenceUV_torusProductEdgeWeight L κ (S z) = w z := by
    unfold referenceUV_torusProductEdgeWeight referenceUV_steinerEdgeWeight
    change ENNReal.ofReal ((1 + dist (0 : ReferenceUVSquareTorus L) (Q (S z)))^2 *
      Real.exp (2*κ*Real.sqrt (dist (0 : ReferenceUVSquareTorus L) (Q (S z))))) = w z
    rw [hz, dist_zero_left]
    unfold w referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    congr 2
  rw [hW, hz', hev, mul_comm]

/-- One positive weight works for both the single-shell mass and
the two-moment estimate on the difference of the smoothed bubbles. -/
theorem referenceUV_torusShellAndBubbleBudgets :
    ∃ κ > 0, ∃ C > 0, ∃ A > 0,
      (∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (k : ℤ), 0 < k → k ≤ M →
        ∀ ω₀, (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω₀ κ x ∂volume) ≤
          ENNReal.ofReal (C*(2 : ℝ)^(-k))) ∧
      (∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (h : ℤ) (n p : ℕ),
        0 ≤ h → h+((n+p : ℕ):ℤ) ≤ M →
        ∀ (v : ReferenceUVSquareTorus L → ℂ), Continuous v →
          ContDiff ℝ 2 (v ∘ referenceUV_toSquareTorus L) →
          ∀ (D : ReferenceUVSquareTorus L → ℝ≥0∞), Measurable D →
            (∀ z, ‖iteratedFDeriv ℝ 2 (v ∘ referenceUV_toSquareTorus L) z‖ₑ ≤
              D (referenceUV_toSquareTorus L z)) →
            ∀ ω₀, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
              ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω₀) z -
                referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω₀) z‖ₑ) ≤
              ((∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z*D z)*ENNReal.ofReal A)*
                referenceUV_uvNormScale (h+(n:ℤ))) := by
  obtain ⟨κ₁,C,hκ₁,hC,hs⟩ := referenceUV_torusShellEdgeMass_le 1 (by norm_num)
  obtain ⟨κ₂,A,hκ₂,hA,hb⟩ := referenceUV_smoothedBubble_difference_weighted 1 (by norm_num)
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  have hstop (L : ℝ) (h : ℤ) (hL : 1 ≤ L) (hh : 0 ≤ h) : 1 ≤ L*(2:ℝ)^h :=
    one_le_mul_of_one_le_of_one_le hL (one_le_zpow₀ (by norm_num) hh)
  refine ⟨κ,hκ,C,hC,A,hA,?_,?_⟩
  · intro L _ hL hL₁ M k hk hkM ω₀
    exact hs L hL M k ω₀ κ hk.le hkM (hstop L k hL₁ hk.le) (min_le_left _ _)
  · intro L _ hL hL₁ M h n p hh hM v hv hdiff D hDm hD ω₀
    have H := hb L hL M h n p ω₀ κ hh hM (hstop L h hL₁ hh) hκ.le (min_le_right _ _) v hv hdiff D hDm hD
    rw [uvScaleMoment _ A hA.le, ← mul_assoc] at H
    exact H

end TiltedIsing.Impl.RG
