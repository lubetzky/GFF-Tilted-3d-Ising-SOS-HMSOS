-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedLog
import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets

/-! # Uniform smooth quadrature on the matched stopping history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped ContDiff

/-- The matched linear differential fixes the adapted change of
coordinates to the one from the same physical family member. -/
theorem lastMode_matchedAdaptedCoordinateEquiv_eq
    (F : DressedDispersionSourceExactZeroFamily)
    (a : DressedSourceParameter F.s₀.1 F.bStar)
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (hP : M.physical = F.physicalSetup a) :
    M.infrared.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a := by
  let A₀ := dressedSourceAdaptedCoordinateEquiv F.toSmall a
  apply ContinuousLinearEquiv.ext
  funext q
  have hlinear : physicalDispersionLinearPlus M.physical q =
      ((M.infrared.A q).1 : ℂ) + Complex.I * (M.infrared.A q).2 :=
    (congrFun M.linear_eq.1 q).symm.trans (M.infrared.linear_plus_coordinates q)
  have hA₀ : A₀ q = Complex.equivRealProd (physicalDispersionLinearPlus M.physical q) := by
    rw [hP]
    change dressedSourceAdaptedCoordinateMap F.toSmall a q = _
    simp [dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      DressedDispersionSourceExactZeroFamily.physicalSetup]
  rw [hA₀, hlinear]
  apply Prod.ext <;> simp [Complex.equivRealProd, Complex.mul_re, Complex.mul_im]

/-- The smooth bulk integral approximates the smooth part of the full
shifted grid of the matched stopping history, uniformly in the twist
and the exact-zero parameter. The running normalizations in the
logarithm are those of the discarded moment (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.smoothGridLog_sumError_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) (H b : ℝ) (hH : 0 < H) (hb : 0 < b) :
    ∃ K > 0, ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
        b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
        ∀ E : ℝ, 0 ≤ E → E * δ ^ 2 ≤ 1 / 2 →
        (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ ^ 2) →
        let Γ := torusFirstStepModePeriodLattice T
        let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
        let Z := M.bulk.referenceNormalization
        let z j := Z (j + 1) / Z j - 1
        let f j ν k := lastModeGridSmoothLog M.infrared (z j) j
          (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
        let V : ℝ := rgTorusVolume T
        letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        ‖(∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
             lastModeGridSmoothLog M.infrared (z j) j (finiteVolumeBBFGridMomentum Γ τ k)) -
          (V / (2 * Real.pi)^2 : ℝ) *
            (∑ j ∈ Finset.range S.J, ∑ ν : Fin 2, ∫ k : FourierTorus, f j ν k)‖ ≤ K * E * δ ^ 2 := by
  let A := 2 * (dressedSourceChartControl F.source).matrixBound
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hA : 0 < A := mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos
  have hI : 0 < I :=
    mul_pos (by norm_num) (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall))
  obtain ⟨_, C, B, hC, hB, hχ⟩ := isGevreyTwo_ofReal F.source.cutoffGevreyTwo
  obtain ⟨K, hK, hgrid⟩ := lastMode_smoothGridLog_sumError_le_of_chartBounds H B C A I b
    hH hB hC hA hI hb
  refine ⟨K, hK, ?_⟩
  intro a β w Dk δ M hP hc T y S hT hN hstop E hE hsmall hz
  have hAeq := lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP
  have hχeq : M.infrared.shell.chi = F.source.chart.chi := by
    rw [hc, hP]
    rfl
  let Z := M.bulk.referenceNormalization
  let z := fun j => Z (j + 1) / Z j - 1
  have hz' (j : ℕ) (hj : j < S.J) : |z j| ≤ E * δ^2 := by
    have heq : (z j : ℂ) = M.torusHistory.z (j + 1) := by
      change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
      push_cast
      rfl
    simpa only [← heq, Complex.norm_real, Real.norm_eq_abs] using hz j hj
  have he := hgrid M.infrared
    (by rw [hAeq]; exact F.toSmall.adaptedCoordinateEquiv_norm_le a)
    (by rw [hAeq]; exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a)
    (by rw [hχeq]; exact hχ) T hT hN y S.J hstop z (E * δ^2)
    (mul_nonneg hE (sq_nonneg _)) hsmall hz'
  simpa only [mul_assoc] using he

end TiltedIsing.Impl.Transfer
