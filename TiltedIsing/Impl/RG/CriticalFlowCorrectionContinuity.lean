-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMovingChart
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
import TiltedIsing.Impl.RG.CoefficientRgSampledShellPairingContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CoefficientRgSampledWickStepContinuity
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Continuity through the physical change of cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The actual moving correction line is jointly continuous on the
physical chart. Its common zero plateau avoids a division at the moving
Fermi point. Compactness of the closed parameter ball bounds its
momentum support before the correction is integrated. -/
theorem physicalPacketFour_correctionPairing_continuous
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (l m : JetLeg × (ℤ × ℤ)) :
    Continuous fun y => (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))).value l m := by
  let Y := DressedSourceParameter s.val b
  let O := P.O i
  obtain ⟨_, hA, hProfile, _, hDisp⟩ := physicalPacketFour_outerChart_continuous P i
  have hS (y : Y) : (O y).shell.dStar = s := (P.chart i y).1
  have hOuter (y : Y) : infraredScale (O y).shell 0 = s.val := by
    simp [infraredScale, hS]
  have hNative (y : Y) : infraredScale (movingNativeChart (O y)).shell 0 = s.val / 2 := by
    unfold infraredScale
    rw [pow_zero, div_one]
    change (O y).shell.dStar.val / 2 = _
    rw [hS]
  let scale (d : ℝ) (z : Y × (ℝ × ℝ)) := (z.1, d⁻¹ • z.2)
  have hscale (d : ℝ) : Continuous (scale d) := by
    dsimp only [scale]
    fun_prop
  let arg (d : ℝ) (z : Y × (ℝ × ℝ)) := (z.1, (O z.1).A (d⁻¹ • z.2))
  have harg (d : ℝ) : Continuous (arg d) := continuous_fst.prodMk (hA.comp (hscale d))
  have hNum : Continuous fun z : Y × (ℝ × ℝ) => movingNativeCorrectionNumerator (O z.1) z.2 := by
    have h₁ := hProfile.comp (harg s.val)
    have h₂ := TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous.comp
      ((harg (s.val / 2)).snd)
    apply (Complex.continuous_ofReal.comp (h₁.sub h₂)).congr
    intro z
    simp only [arg, movingNativeCorrectionNumerator, adaptedInfraredCutoff,
      nativeAdaptedInfraredCutoff, hOuter, hNative]
    rfl
  have hSupport (y : Y) (w : Fin 2) :
      Function.support (movingNativeCorrectionSymbol (O y) w) ⊆
        adaptedInfraredMomentumAnnulus (O y) 0 := by
    intro q hq
    apply movingNativeCorrection_support (O y)
    intro hz
    exact hq (by simp only [movingNativeCorrectionSymbol, hz, zero_div])
  have hSym (w : Fin 2) : Continuous (fun z : Y × (ℝ × ℝ) =>
      movingNativeCorrectionSymbol (O z.1) w z.2) := by
    apply coefficientRgSampledShellMultiplier_continuous_of_annularSupport O 0 _
      (fun z => movingNativeCorrectionNumerator (O z.1) z.2)
      (fun z => localDispersion (O z.1).shell w z.2) hNum (hDisp w)
    · simp only [hOuter]
      exact continuous_const
    · exact hA
    · exact fun _ => rfl
    · exact fun y => hSupport y w
    · exact fun y q => movingNativeCorrection_denominator_ne_zero (O y) w
  letI compactParameter : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  have hInv := (coefficientRgSampledChartOperators_continuous_of_joint O hA).2
  let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  obtain ⟨v, _, hI⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set Y).Nonempty from ⟨y₀, Set.mem_univ _⟩) hInv.norm.continuousOn
  let I := ‖jetAdaptedMomentumInverse (O v)‖
  apply coefficientRgSampledShellPairing_continuous_of_compactSupport O
    (fun y => movingNativeCorrectionSymbol (O y)) hSym (I * (2 * s.val)) _ l m
  intro y w q hOut
  by_contra hn
  apply hOut
  rw [Metric.mem_closedBall, dist_zero_right]
  have hAnn := hSupport y w hn
  exact (jetShell_adaptedAnnulus_le_lowRadius (O y) (h := 0) le_rfl q hAnn).trans (by
    rw [hOuter]
    exact mul_le_mul_of_nonneg_right (hI (Set.mem_univ y)) (by positivity [s.property]))

/-- The actual normalized cutoff correction is continuous coefficientwise
under the ordinary marked endpoint reserves. It uses the full
compensated input before evaluating its untrimmed output. -/
theorem physicalPacketFour_correctedEndpoint_continuous_of_outerCoefficients
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights) :
    let Y := DressedSourceParameter s.val b
    let O := P.O i
    ∀ (V : ∀ y : Y, JetKernel (O y).shell.p) {κ ρ c₁ cΓ x : ℝ},
    0 < κ → 0 < ρ → 0 ≤ c₁ → 0 < cΓ → 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ y, (V y).normAt κ (2 * ρ) s.val ≤ ENNReal.ofReal x) →
    (∀ y, JetKernelTreeShellControl
      (sourceRGShellPairing (O y) (movingNativeCorrectionSymbol (O y))) κ s.val c₁ cΓ) →
    (∀ n l z, Continuous fun y => (V y).value n l z) →
    ∀ n l z, Continuous fun y => (physicalNativeUVBulkKernel (O y) (V y)).value n l z := by
  intro Y O V κ ρ c₁ cΓ x hκ hρ hc₁ hcΓ hx hsmall hR hNorm hShell hCoeff n l z
  let g (y : Y) := sourceRGShellPairing (O y) (movingNativeCorrectionSymbol (O y))
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  have hNorm₁ (y : Y) : (V y).normAt κ ρ s.val ≤ ENNReal.ofReal x := by
    apply le_trans _ (hNorm y)
    unfold JetKernel.normAt
    apply ENNReal.tsum_le_tsum
    intro d
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hρ.le (by linarith) _) (Real.rpow_nonneg s.property.le _))) le_rfl
  have hp := (physicalPacketFour_outerChart_continuous P i).1
  have h := coefficientRgSampledWick_normalizedStep_continuous_of_normReserve
    (fun y => (O y).shell.p) g V (fun _ => 1) hκ hρ s.property
    (by norm_num : (1 : ℝ) < 2) hc₁ hcΓ hx (ε := 0) (by norm_num)
    (fun _ => by simp) (fun _ => one_ne_zero) continuous_const
    (fun _ => by simpa using hR) hsmall hNorm₁ hNorm hShell hp
    (physicalPacketFour_correctionPairing_continuous P i) hCoeff n l z
  exact h.congr (fun y => by simp [physicalNativeUVBulkKernel, g, JetKernel.normalize])

end TiltedIsing.Impl.RG.Packet3
