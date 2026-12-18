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

/-- The signed mode bound follows from the tested smoothed coefficient with
the Gaussian Fourier multiplier and the torus area restored. -/
theorem packet9UV_quadraticMode_bound_of_smoothedPairing
    {w : ℝ} (hw : 0 < w) {T : ℝ} (hT : 0 < T) [Fact (0 < T)] (hT₁ : 1 ≤ T)
    (χ : Fin 2 → Bool) (n : Fin 2 → ℤ × ℤ) {γ : ℝ} (hγ : 0 < γ)
    (hPair : ∀ (F : (ℝ × ℝ) → ℂ), Measurable F → (∀ y, ‖F y‖ ≤ 1) →
      ∃ A ≥ (0 : ℝ), ∀ top M r,
        ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopSmoothed T w hT hw top M r χ]‖ * γ^r ≤ A) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ top M r,
      let H := ∫ᵛ y, (∏ i, referenceUV_sourceFourierTest T (n i) (y (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T w hT hw)
            top 0 M χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)]
      ENNReal.ofReal γ ^ r * ‖H‖ₑ ≤ C := by
  classical
  let F y := referenceUV_densityPhase T (-n 1) (referenceUV_toSquareTorus T y)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let g := gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) T (-n 1)
  let scale : ℂ := (T : ℂ)^2 * g⁻¹
  have hF : Measurable F := (continuous_densityPhase T _).measurable.comp
    (referenceUV_toSquareTorus_measurable T)
  have hFn : ∀ y, ‖F y‖ ≤ 1 := fun y => (densityPhase_norm T _ _).le
  obtain ⟨A, _, hBound⟩ := hPair F hF hFn
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := (hPot T hT hT₁).continuous
  refine ⟨‖scale‖ₑ * ENNReal.ofReal A, by finiteness, ?_⟩
  intro top M r H
  let X := nativeUVC3TopSmoothed T w hT hw top M r χ
  have hRead :
      H = if n 0 + n 1 = 0 then scale * (∫ᵛ y, F y ∂[B; X]) else 0 := by
    let μ := nativeUVC3TopCoefficient T w hT hw top 0 M r χ Fin.elim0 (.inr 1)
    let : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
    let : IsFiniteMeasure μ.variation := topCoefficient_finiteVariation (r := r) T hT w hw hv top 0 M χ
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
      change (T : ℂ)^2 * ((∫ᵛ y, F y ∂[B; X])/g) = _
      simp only [scale, div_eq_mul_inv, mul_assoc, mul_comm g⁻¹]
    · rfl
  rw [hRead]
  split_ifs
  · rw [enorm_mul, mul_left_comm, mul_comm (ENNReal.ofReal γ ^ r)]
    apply mul_le_mul' le_rfl
    rw [← ofReal_norm, ← ENNReal.ofReal_pow hγ.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hBound top M r)
  · simp

end TiltedIsing.Impl.RG.Weak51
