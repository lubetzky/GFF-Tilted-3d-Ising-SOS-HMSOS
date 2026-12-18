-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeBareVertex
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedTotalVariation
import TiltedIsing.Impl.Reference.C3WardUVScalarCharacter
import all TiltedIsing.Impl.Reference.C3WardUVScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Cutoff control of the quadratic scalar tested at labelled UV modes -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The restored quadratic Fourier coefficient is uniformly bounded and
converges at fixed period. Its two source labels retain the transfer
condition, and the smoothing multiplier is removed before taking the
cutoff limit. -/
theorem packet9UV_quadraticMode_control
    {T w : ℝ} (hT : 0 < T) [Fact (0 < T)] (hT₁ : 1 ≤ T) (hw : 0 < w)
    (top : NativeUVC3TopDilation) :
    ∃ γ > (0 : ℝ), ∀ (χ : Fin 2 → Bool) (n : Fin 2 → ℤ × ℤ),
      let H (M r : ℕ) := ∫ᵛ y, (∏ i, referenceUV_sourceFourierTest T (n i) (y (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T w hT hw)
            top 0 M χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)]
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        (∀ M r, ENNReal.ofReal γ ^ r * ‖H M r‖ₑ ≤ C) ∧
        ∀ r, ∃ z : ℂ, Tendsto (fun M => H M r) atTop (𝓝 z) := by
  classical
  obtain ⟨γ, hγ, A, hA, control⟩ := nativeUVC3TopSmoothed_totalVariation w hw top
  refine ⟨γ, hγ, ?_⟩
  intro χ n H
  let L : Ici (1 : ℝ) := ⟨T, hT₁⟩
  obtain ⟨U, _, hUV, hMass, _, _⟩ := control χ
  let X (M r : ℕ) := nativeUVC3TopSmoothed T w hT hw top M r χ
  let G := ENNReal.ofReal γ
  let F y := referenceUV_densityPhase T (-n 1) (referenceUV_toSquareTorus T y)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let g := gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) T (-n 1)
  let scale : ℂ := (T : ℂ)^2 * g⁻¹
  have hF : Measurable F := (continuous_densityPhase T _).measurable.comp
    (referenceUV_toSquareTorus_measurable T)
  have hFn : ∀ y, ‖F y‖ ≤ 1 := fun y => (densityPhase_norm T _ _).le
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hVolume (M r : ℕ) :
      G^r * (X M r).variation univ ≤ A + A := by
    have hDiff := hUV L top M r
    change G^r * VectorMeasure.etvDist (X M r) (U L r) ≤ _ at hDiff
    have hSum : (X M r).variation univ ≤
        VectorMeasure.etvDist (X M r) (U L r) + (U L r).variation univ := by
      conv_lhs => rw [show X M r = (X M r - U L r) + U L r by abel]
      exact (VectorMeasure.variation_add_le (μ := X M r - U L r) (ν := U L r) univ).trans_eq
        (Measure.add_apply _ _ _)
    refine (mul_le_mul' le_rfl hSum).trans ?_
    rw [mul_add]
    refine add_le_add (hDiff.trans ?_) (hMass L r)
    exact mul_le_of_le_one_right'
      (pow_le_one₀ (by norm_num) (le_of_lt (by norm_num [ENNReal.div_lt_iff])))
  have hUfinite (r : ℕ) : IsFiniteMeasure (U L r).variation := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    intro htop
    have h := hMass L r
    rw [htop, ENNReal.mul_top (pow_ne_zero _ hG)] at h
    exact hA (top_le_iff.mp h)
  have hXfinite (M r : ℕ) : IsFiniteMeasure (X M r).variation := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    intro htop
    have h := hVolume M r
    rw [htop, ENNReal.mul_top (pow_ne_zero _ hG)] at h
    exact (ENNReal.add_ne_top.mpr ⟨hA, hA⟩) (top_le_iff.mp h)
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := (hPot T hT hT₁).continuous
  have hRead (M r : ℕ) :
      H M r = if n 0 + n 1 = 0 then scale * (∫ᵛ y, F y ∂[B; X M r]) else 0 := by
    let μ := nativeUVC3TopCoefficient T w hT hw top 0 M r χ Fin.elim0 (.inr 1)
    let : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
    let : IsFiniteMeasure μ.variation := topCoefficient_finiteVariation T hT w hw hv top 0 M χ
      Fin.elim0 (.inr 1)
    unfold H
    have hf := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) T hT w hw hv top 0 M χ
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    simp only [Nat.cast_zero] at hf
    rw [hf]
    simp_rw [Fin.prod_univ_two, packet9UV_sourceFourierTest_eq_densityPhase]
    rw [packet7C3WardRestoredScalar_characterPair T (n 0) (n 1) μ]
    split_ifs
    · rw [packet7C3WardUVScalar_fourier_eq_smoothed_div T w hT hw top M r χ hv]
      change (T : ℂ)^2 * ((∫ᵛ y, F y ∂[B; X M r])/g) = _
      simp only [scale, div_eq_mul_inv, mul_assoc, mul_comm g⁻¹]
    · rfl
  refine ⟨‖scale‖ₑ*(A+A), (by finiteness), ?_, ?_⟩
  · intro M r
    rw [hRead]
    split_ifs
    · rw [enorm_mul, mul_left_comm]
      apply mul_le_mul' le_rfl
      refine (mul_le_mul' le_rfl ?_).trans (hVolume M r)
      refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
      simp only [B, ContinuousLinearMap.opENorm_mul, one_mul]
      rw [← lintegral_one]
      exact lintegral_mono (fun y => by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hFn y))
    · simp
  · intro r
    by_cases hsum : n 0 + n 1 = 0
    · have hpow : Tendsto (fun M : ℕ => (3/4 : ℝ≥0∞)^M) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [ENNReal.div_lt_iff])
      let g₀ := G^r
      have hg₀ : g₀ ≠ 0 := pow_ne_zero _ hG
      have hg₀t : g₀ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have hDelta (M : ℕ) : (U L r - X M r).variation univ ≤ (g₀⁻¹*A)*(3/4 : ℝ≥0∞)^M := by
        have h := hUV L top M r
        change g₀ * VectorMeasure.etvDist (X M r) (U L r) ≤ _ at h
        rw [VectorMeasure.etvDist_comm] at h
        have hh := mul_le_mul' (le_refl g₀⁻¹) h
        rwa [ENNReal.inv_mul_cancel_left hg₀ hg₀t, ← mul_assoc] at hh
      have hτ : Tendsto (fun M : ℕ => (U L r - X M r).variation univ) atTop (𝓝 0) := by
        have hh := ENNReal.Tendsto.const_mul hpow
          (a := g₀⁻¹*A) (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hg₀) hA))
        rw [mul_zero] at hh
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
          (fun _ => zero_le) hDelta
      let : IsFiniteMeasure (U L r).variation := hUfinite r
      have h := pair_tendsto_of_variation (U L r) (fun M => X M r) (fun M => hXfinite M r)
        hτ F hF 1 hFn
      exact ⟨_, (h.const_mul scale).congr fun M => (by rw [hRead, ite_eq_left hsum])⟩
    · exact ⟨0, tendsto_const_nhds.congr fun M => (by rw [hRead, ite_eq_right hsum])⟩

end TiltedIsing.Impl.RG.Weak51
