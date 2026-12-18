-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeCellMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.RG.UVFixedPeriodWeight
import Mathlib.Tactic

/-! # Cutoff-uniform joint mass on the retained cell -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- At a fixed admissible period, the signed positive-field C.3
coefficients transported to the cell have a summable joint bound
with the three fugacities chosen before the upper cutoff. -/
theorem packet9UV_nativeCell_uniformJointMass
    (D : AdaptedInfraredCutoffData) {L T w c : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hT₁ : 1 ≤ T) [Fact (0 < T)] (hw : 0 < w) (hc : 0 ≤ c)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ a > (0 : ℝ≥0∞), ∃ b > (0 : ℝ≥0∞), ∃ γ > (0 : ℝ≥0∞),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (top : NativeUVC3TopDilation) (M : ℕ),
          (∑' r : ℕ, ∑' m : ℕ, ∑' f : ℕ,
            if hf : 2 ≤ f ∧ Even f then
              γ ^ r * b ^ m * a ^ f *
                ∑ χ : Fin m → Bool, ∑ α : Fin f → Bool × Bool,
                  tvV2 D c L univ (packet9UVNativeCellMeasure L (L/T)
                    (nativeUVC3TopCoefficient T w hT hw top 0 M r χ α
                      (packet8UVNativeAnchor (by omega))))
            else 0) ≤ C := by
  classical
  obtain ⟨κ, hκ, ρ, hρ, g, hg, N, _, H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact {w} isCompact_singleton
      (by simpa using hw) ε hε hsmall
  obtain ⟨hAbs, _⟩ := H g hg.le le_rfl w (mem_singleton w) T hT hT₁
  let B := packet8UVTorusSize D L
  let R := ENNReal.ofReal (Real.exp (c * Real.sqrt B))
  let A := ENNReal.ofReal (referenceUV_fermionFugacity ε 0)
  let S := referenceUV_sourceFugacity ρ 0
  let E := ENNReal.ofReal ((1 + B)^2)
  have hR : 0 < R := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA : 0 < A := by
    apply ENNReal.ofReal_pos.mpr
    simp [referenceUV_fermionFugacity, inv_pos.mpr hε]
  have hS : 0 < S := by simpa [S, referenceUV_sourceFugacity] using hρ
  refine ⟨A / R, ENNReal.div_pos_iff.mpr ⟨hA.ne', hRt⟩, S / R, ENNReal.div_pos_iff.mpr ⟨hS.ne', hRt⟩,
    ENNReal.ofReal g, ENNReal.ofReal_pos.mpr hg, E * ENNReal.ofReal N, by finiteness, ?_⟩
  intro top M
  have hbound : referenceUV_uvJointMass (ENNReal.ofReal g) S
      (nativeUVC3TopSteinerInputMass T w hT hw top M 0 κ
        (referenceUV_fermionFugacity ε 0)) ≤ ENNReal.ofReal N := by
    simpa [referenceUV_uvNormScale, S] using (hAbs top M 0 (Nat.zero_le M)).2
  refine le_trans ?_ (mul_le_mul' le_rfl hbound)
  unfold referenceUV_uvJointMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun m =>
    ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f ∧ Even f
  · rw [dite_eq_left hf, nativeUVC3TopSteinerInputMass, dite_eq_left hf]
    have hweight (z : RelV2 (f + m)) : weightV2 D c L z ≤ E * R ^ f * R ^ m := by
      refine (weightV2_le_fixedPeriod D hL hc z).trans_eq ?_
      have hx : Real.exp (c * ((f + m : ℕ) : ℝ) * Real.sqrt B) =
          (Real.exp (c * Real.sqrt B)) ^ (f + m) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hx, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Real.exp_nonneg _), pow_add]
      simp [E, R, B, mul_assoc]
    have hsum (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :
        let j := packet8UVNativeAnchor (f := f) (m := m) (by omega)
        let μ := nativeUVC3TopCoefficient T w hT hw top 0 M r χ α j
        tvV2 D c L univ (packet9UVNativeCellMeasure L (L/T) μ) ≤
          (E * R ^ f * R ^ m) *
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
      intro j μ
      letI : Nonempty (Fin f ⊕ Fin m) := ⟨j⟩
      refine (tvV2_nativeCellMeasure_le D c L (L/T) μ).trans ?_
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      exact lintegral_mono fun x => (hweight _).trans
        (le_mul_of_one_le_right' (referenceUV_torusSteinerWeight_one_le T κ hκ.le x))
    have hAR : A / R * R = A := ENNReal.div_mul_cancel hR.ne' hRt
    have hSR : S / R * R = S := ENNReal.div_mul_cancel hR.ne' hRt
    calc
      _ ≤ ENNReal.ofReal g ^ r * (S / R) ^ m * (A / R) ^ f *
          ∑ χ : Fin m → Bool, ∑ α : Fin f → Bool × Bool,
            (E * R ^ f * R ^ m) *
              ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂
                (nativeUVC3TopCoefficient T w hT hw top 0 M r χ α
                  (packet8UVNativeAnchor (by omega))).variation :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => hsum χ α)
      _ = _ := by
        simp only [← Finset.mul_sum, packet8UVNativeAnchor]
        rw [← mul_assoc (ENNReal.ofReal g ^ r * (S / R) ^ m * (A / R) ^ f),
          show ENNReal.ofReal g ^ r * (S / R) ^ m * (A / R) ^ f * (E * R ^ f * R ^ m) =
          E * (ENNReal.ofReal g ^ r * ((S / R) * R) ^ m * ((A / R) * R) ^ f) by
            rw [mul_pow, mul_pow]
            ring, hAR, hSR]
        have hF : 0 ≤ referenceUV_fermionFugacity ε 0 :=
          div_nonneg (Real.sqrt_nonneg _) hε.le
        simp only [A, ENNReal.ofReal_pow hF, mul_assoc]
  · rw [dite_eq_right hf]
    exact zero_le

end TiltedIsing.Impl.RG.Weak51
