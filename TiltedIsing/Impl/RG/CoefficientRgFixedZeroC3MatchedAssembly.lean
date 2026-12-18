-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSectorC3
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # The full-scale (C.3) target of the prescribed-zero solve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell

/-- The Kasteleyn source with (C.3) in the dressing data of §5.4.3 [`sec:physical-matching`].
The bare symbol and its two zeros are inherited from the Kasteleyn source. -/
@[expose] noncomputable def kasteleynDressedDispersionSourceDataC3
    (w : LiquidHoneycombWeights) : DressedDispersionSourceData :=
  let S := kasteleynDressedDispersionSourceData w
  { S with
    chart := { S.chart with
      chi := unitProfile
      chi_radial := by intro q r h; simp only [unitProfile, h]
      chi_one := fun q hq => by
        have hπ : 0 < Real.pi / 3 := by positivity
        unfold unitProfile
        apply (theta_one_iff width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg q))).mpr
        unfold width
        nlinarith [mul_le_mul_of_nonneg_left hq hπ.le]
      chi_zero := fun q hq => by
        have hπ : 0 < Real.pi / 3 := by positivity
        unfold unitProfile
        apply theta_zero width_pos width_le_half_pi
        unfold width
        nlinarith [mul_le_mul_of_nonneg_left hq hπ.le] }
    cutoffGevreyTwo := TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
    cutoffEven := by intro q; simp [unitProfile, momentumNorm]
    cutoffAntitone := by
      intro q r h
      change unitProfile r ≤ unitProfile q
      have hπ : 0 < Real.pi / 3 := by positivity
      unfold unitProfile
      rw [theta_of_nonneg width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg r)),
        theta_of_nonneg width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg q))]
      apply cdf_mono
      apply div_le_div_of_nonneg_right _ width_pos.le
      linarith [mul_le_mul_of_nonneg_left h hπ.le] }

/-- A common moving family and weight curve for the full-scale (C.3) solve.
At each selected trial point the production certificate uses that weight
and that family's dressed symbol. All matched parameters precede temperature.
This is the internal analogue of the native matched tie. -/
@[expose] def CoefficientRgNativeMatchedTieC3 (F : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  ∀ (B : Set OpenDensitySimplex), IsCompact B →
    ∃ (W : CoefficientRgCompactLiquidWeightSet) (MP : CoefficientRgMatchedFlowParameters)
      (G : W.weights → DressedDispersionSourceFastFamily)
      (w : B × DressedSourceParameter MP.s₀.val MP.bStar → W.weights) (C₁ β₀ : ℝ),
      0 < MP.Cd ∧ 0 < MP.cd ∧ 0 < C₁ ∧ 0 < β₀ ∧
      ∃ hScale : ∀ i, (G i).s₀ = MP.s₀,
      ∃ hRadius : ∀ i, (G i).bStar = MP.bStar,
      (∀ i, (G i).source.chart.D = kasteleynBareDispersion i.val ∧
        (G i).source.chart.p = kasteleynFamilyPoint i.val ∧
        (G i).source.chart.chi = unitProfile) ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (τ : B),
        ∃ y : DressedSourceParameter MP.s₀.val MP.bStar,
          let i := w (τ, y)
          let z : DressedSourceParameter (G i).s₀.val (G i).bStar :=
            ⟨y.val, by simpa only [hScale i, hRadius i] using y.property⟩
          let P := sourceFastSetup (G i) z
          CoefficientRgPhysicallyMatchedDispersionAtParamsC3 (F.slice β) β hβ ξ
            (coefficientRgMemSliceParameterRange F hξ β) MP i.val P ∧
          (∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
            k = coefficientRgOrientedFermiMomentum τ.val ∨ k = -coefficientRgOrientedFermiMomentum τ.val) ∧
          ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
            coefficientRgLiquidWeightRatioDistance i.val τ.val +
              CoefficientRgDressedDispersionC3Deviation P τ.val j k ≤
                C₁ * coefficientRgMovingScale MP.Cd MP.cd β

/-- Conditional assembly, using the matched witness and geometry from
the same point of the moving (C.3) family. -/
theorem coefficientRgFixedZeroTuningStatementC3_of_nativeMatchedTie
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hTie : CoefficientRgNativeMatchedTieC3 F) :
    CoefficientRgFixedZeroTuningStatementC3 F := by
  intro B hB
  obtain ⟨W, MP, G, w, C₁, β₀, hCd, hcd, hC₁, hβ₀, hs, hb, _, hMatched⟩ := hTie B hB
  refine ⟨MP, MP.Cd, MP.cd, C₁, β₀, hCd, hcd, hC₁, hβ₀, ?_⟩
  intro β hβ hβr ξ hξ τ hτ
  obtain ⟨y, hTieAt, hZero, hClose⟩ := hMatched β hβ hβr ξ hξ ⟨τ, hτ⟩
  exact ⟨_, _, hTieAt, hZero, hClose⟩

/-- Changing the source bump leaves the restart scale at half the moving
outer scale. The resulting chart fails the scale equality in the (C.3)
tie to the same fast family at its original scale. -/
theorem physicalNativeRestart_scale_ne_outer (A : AdaptedInfraredCutoffData) :
    (physicalNativeShellChart (movingNativeChart A)).shell.dStar.val ≠ A.shell.dStar.val := by
  change A.shell.dStar.val / 2 ≠ A.shell.dStar.val
  linarith [A.shell.dStar.property]

/-- On a (C.3)-dressed outer chart the restart correction is the
production matching shell, with the same adapted coordinates and the
same full denominator. This is a multiplier identity before either
history integrates the shell. -/
theorem movingNativeCorrection_eq_criticalMatchingShell_of_C3
    (A : AdaptedInfraredCutoffData) (hχ : A.shell.chi = unitProfile)
    (i : Fin 2) (q : ℝ × ℝ) :
    movingNativeCorrectionSymbol A i q =
      criticalMatchingShell (criticalHalfCutoff A) (adaptedInfraredCutoff A 0) false i q := by
  have hcut : nativeAdaptedInfraredCutoff (movingNativeChart A) 0 q =
      adaptedInfraredCutoff (criticalHalfCutoff A) 0 q := by
    simp only [nativeAdaptedInfraredCutoff, adaptedInfraredCutoff]
    change unitProfile (A.A ((infraredScale (movingNativeChart A).shell 0)⁻¹ • q)) =
      A.shell.chi (A.A ((infraredScale (movingNativeChart A).shell 0)⁻¹ • q))
    rw [hχ]
  rw [movingNativeCorrectionSymbol, movingNativeCorrectionNumerator, hcut]
  rfl

end TiltedIsing.Impl.RG.Packet3
