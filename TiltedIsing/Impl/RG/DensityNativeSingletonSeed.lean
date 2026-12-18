-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialCorrection
public import TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import TiltedIsing.Impl.RG.DensityInitialContractions
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry

/-! # The corrected native singleton at shell zero -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped NNReal ENNReal

local instance packet8DensityNativeSingletonSeedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The shell-zero derivative of the corrected source is the signed
outer singleton together with its covariance correction. -/
theorem Packet8NativeTrajectoryAt.initialSingleton_eq_outerCarry_add_marked_of_corrected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (e : CoefficientRgEdge)
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (hσ : 0 < σ) (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤) :
    let U := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single e 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.sourceField (E := {e})) 0) (fun _ => 1) =
      sourceRGRawAdd U (sourceRGRawMarkedContraction g T.outerInput.value U) := by
  intro U g
  have hCorrection := T.correctedSource_singleton_eq_outerCorrection_of_markedNorm hσ hMarked e
  change T.correctedSource [e] = orderedField g (fun word => if word = [] then T.outerInput.value else U) [e]
    at hCorrection
  rw [orderedField_singleton_eq_carry_add_marked] at hCorrection
  simp only [List.cons_ne_nil, ite_false, ite_true] at hCorrection
  exact (T.initialSingleton_eq_correctedSource_of_P188 hR hT e).trans hCorrection

/-- The actual corrected singleton has full incoming disc mass at the
native scale when the outer singleton and ordinary interaction meet
the correction-shell bounds. -/
theorem Packet8NativeTrajectoryAt.initialSingleton_discMass_of_outerDiscMass
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (e : CoefficientRgEdge)
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (hσ : 0 < σ) (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let U := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single e 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let s := infraredScale T.outer.shell 0
    let V := T.outerInput
    let U₀ := sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.sourceField (E := {e})) 0) (fun _ => 1)
    Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) →
    V.FiniteAt κ ρ s → (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2 →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell 0) 0 z * ‖U₀ z.1 z.2.1 z.2.2‖) := by
  intro U g s V U₀ ⟨G⟩ hV hSmall hU
  have hScale : infraredScale T.native.shell 0 = s / 2 := by
    exact T.nativeScale_zero_eq.trans (congrArg (· / 2) T.outerScale_zero_eq.symm)
  have hCorr := sourceRGRawNormalizedMarkedContraction_halfDiscMass_of_discMass
    G hκ hρ (1 : ℂ) (by simpa using hSelf) (by simpa using hBranch) V hV hSmall U hU
  simp only [sourceRGRawNormalize, inv_one, one_pow, one_mul] at hCorr
  have hCarry : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z * ‖U z.1 z.2.1 z.2.2‖) := by
    apply (hU.mul_left 4).of_nonneg_of_le
    · intro z
      unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity [G.scale_pos]
    · intro z
      have hWeight := hmsosSampledSourceDiscWeight_normalized_half_le hκ.le hρ.le G.scale_pos
        0 (1 : ℂ) (by norm_num) z
      simp only [inv_one, norm_one, one_pow, mul_one] at hWeight
      exact (mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)).trans_eq (by ring)
  change Summable fun z => hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell 0) 0 z *
    ‖U₀ z.1 z.2.1 z.2.2‖
  rw [hScale, show U₀ = sourceRGRawAdd U (sourceRGRawMarkedContraction g V.value U) from
    T.initialSingleton_eq_outerCarry_add_marked_of_corrected e hR hT hσ hMarked]
  apply (hCarry.add hCorr).of_nonneg_of_le
  · intro z
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  · intro z
    simp only [sourceRGRawAdd, ← mul_add]
    apply mul_le_mul_of_nonneg_left (norm_add_le _ _)
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]

end TiltedIsing.Impl.RG
