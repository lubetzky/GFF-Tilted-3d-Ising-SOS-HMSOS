-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeCellUniformMass
import TiltedIsing.Impl.RG.UVFixedPeriodWeight
import Mathlib.Tactic

/-! # Period-uniform coupling budget for the retained UV cell -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- At spatial exponent zero the cell transport costs a period-dependent prefactor.
The field, source and coupling fugacities are chosen before the width, chart and periods. -/
theorem packet9UV_nativeCell_jointMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ a > (0 : ℝ≥0∞), ∃ b > (0 : ℝ≥0∞), ∃ γ > (0 : ℝ≥0∞),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (D : AdaptedInfraredCutoffData) (w : ℝ) (hwK : w ∈ K),
        let hw : 0 < w := hpos hwK
        ∀ {L T : ℝ}, 0 < L → ∀ (hT : 0 < T), 1 ≤ T → ∀ [Fact (0 < T)],
        ∀ (top : NativeUVC3TopDilation) (M : ℕ),
          (∑' r : ℕ, ∑' m : ℕ, ∑' f : ℕ,
            if hf : 2 ≤ f ∧ Even f then
              γ ^ r * b ^ m * a ^ f *
                ∑ χ : Fin m → Bool, ∑ α : Fin f → Bool × Bool,
                  tvV2 D 0 L univ (packet9UVNativeCellMeasure L (L/T)
                    (nativeUVC3TopCoefficient T w hT hw top 0 M r χ α
                      (packet8UVNativeAnchor (by omega))))
            else 0) ≤ ENNReal.ofReal ((1 + packet8UVTorusSize D L)^2) * C := by
  classical
  obtain ⟨κ, hκ, ρ, hρ, g, hg, N, _, H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  let a := ENNReal.ofReal (referenceUV_fermionFugacity ε 0)
  let b := referenceUV_sourceFugacity ρ 0
  have ha : 0 < a := by
    apply ENNReal.ofReal_pos.mpr
    simp [referenceUV_fermionFugacity, inv_pos.mpr hε]
  have hb : 0 < b := by simpa [b, referenceUV_sourceFugacity] using hρ
  refine ⟨a, ha, b, hb, ENNReal.ofReal g, ENNReal.ofReal_pos.mpr hg,
    ENNReal.ofReal N, ENNReal.ofReal_ne_top, ?_⟩
  intro D w hwK hw L T hL hT hT₁ _ top M
  obtain ⟨hAbs, _⟩ := H g hg.le le_rfl w hwK T hT hT₁
  let E := ENNReal.ofReal ((1 + packet8UVTorusSize D L)^2)
  have hbound : referenceUV_uvJointMass (ENNReal.ofReal g) b
      (nativeUVC3TopSteinerInputMass T w hT hw top M 0 κ
        (referenceUV_fermionFugacity ε 0)) ≤ ENNReal.ofReal N := by
    simpa [referenceUV_uvNormScale, b] using (hAbs top M 0 (Nat.zero_le M)).2
  refine le_trans ?_ (mul_le_mul' le_rfl hbound)
  unfold referenceUV_uvJointMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun m =>
    ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f ∧ Even f
  · rw [dite_eq_left hf, nativeUVC3TopSteinerInputMass, dite_eq_left hf]
    have htest (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :
        let j := packet8UVNativeAnchor (f := f) (m := m) (by omega)
        let μ := nativeUVC3TopCoefficient T w hT hw top 0 M r χ α j
        tvV2 D 0 L univ (packet9UVNativeCellMeasure L (L/T) μ) ≤
          E * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
      intro j μ
      let : Nonempty (Fin f ⊕ Fin m) := ⟨j⟩
      refine (tvV2_nativeCellMeasure_le D 0 L (L/T) μ).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      have hx := weightV2_le_fixedPeriod D hL (le_refl (0 : ℝ))
        (packet9UVNativeCellMap L (L/T) x)
      simp only [zero_mul, Real.exp_zero, mul_one] at hx
      exact hx.trans (le_mul_of_one_le_right' (referenceUV_torusSteinerWeight_one_le T κ hκ.le x))
    have hF : 0 ≤ referenceUV_fermionFugacity ε 0 :=
      div_nonneg (Real.sqrt_nonneg _) hε.le
    calc
      _ ≤ ENNReal.ofReal g ^ r * b ^ m * a ^ f *
          ∑ χ : Fin m → Bool, ∑ α : Fin f → Bool × Bool,
            E * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂
              (nativeUVC3TopCoefficient T w hT hw top 0 M r χ α
                (packet8UVNativeAnchor (by omega))).variation :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => htest χ α)
      _ = _ := by
        simp only [← Finset.mul_sum, packet8UVNativeAnchor, a, ENNReal.ofReal_pow hF]
        dsimp only [E]
        ac_rfl
  · rw [dite_eq_right hf]
    exact zero_le

end TiltedIsing.Impl.RG.Weak51
