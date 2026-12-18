-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRun
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInitialFieldBalance
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction

/-! # The running physical singleton from its corrected value envelope -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false in
/-- The corrected germ and its weighted value envelope supply the
signed contracted derivative and absolute rows on the actual native run. -/
theorem Packet8NativeTrajectoryAt.runningSingletonRows_of_initialEnvelope
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) {a c K : P188.Pos} {R : ℝ≥0}
    (hR : 0 < R) (hCorrected : P188.Corrected T a c K R) (r : Fin 3)
    {κ ρ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hζ : ∀ j, T.prescription.normalization j ≠ 0 ∧ ‖(T.prescription.normalization j)⁻¹‖ ≤ 17 / 16)
    (hGram : 50 * Real.sqrt cΓ ≤ ρ)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) c₁ cΓ)
    (hV : ∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ
      (infraredScale T.native.shell j) ≤ ENNReal.ofReal M)
    (hSmall : (c₁ / cΓ) * M < 1 / 2) :
    let E : Finset CoefficientRgEdge := {(0, r)}
    let direction : CoefficientRgFiniteSource E := fun _ => 1
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := E))
    let U j := sourceRGRawOneSource (δ j) direction
    (∃ ε > 0, HmsosSampledSourceValueEnvelope
      (fun t => T.sourceField (t • direction)) ε
      (hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell 0) 0)) →
    (∀ j n α x, DifferentiableAt ℂ (fun t : ℂ => δ j (t • direction) n α x) 0) ∧
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative T.native T.shells T.prescription
      T.compensated T.sourceField (F := E) direction j) ∧
    (∀ j, SourceRGRawExteriorField (U j)) ∧
    (∀ j n α, Summable (U j n α)) ∧
    ∀ j, Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 i *
        ‖U j i.1 i.2.1 i.2.2‖ := by
  intro E direction δ U hEnvelope
  have hZero := T.sourceField_zero E
  have hRatio : Real.sqrt cΓ / ρ ≤ 1 / 50 :=
    (div_le_iff₀ hρ).mpr (by linarith only [hGram])
  have hBase : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have h : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow,
        inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      linarith [Real.le_sqrt_of_sq_le (show (4 / 3 : ℝ) ^ 2 ≤ 2 by norm_num)]
    simp only [norm_one, mul_one]
    linarith only [h, hRatio]
  have hSqrt j : Real.sqrt (‖(T.prescription.normalization j)⁻¹‖ / 2) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [(hζ j).2]⟩
  obtain ⟨hRun, hDeriv, hRows⟩ :=
    hmsosSampledSourceRecursion_of_shellControls T.native T.shells T.prescription T.compensated
      (T.sourceField (E := E)) direction hZero hκ hρ 0
      (fun j => ⟨(hζ j).1, (hζ j).2.trans (by norm_num)⟩)
      G (fun _ => M) (fun _ => hM) hV (fun _ => hSmall) hBase
      (fun j => by linarith only [hSqrt j, hRatio]) (fun j => by linarith only [hSqrt j, hRatio])
      (fun n α x => T.sourceField_differentiableAt_zero_of_corrected hR hCorrected direction n α x)
      hEnvelope
  refine ⟨fun j => (hRun j).1, hDeriv, ?_, hRows, ?_⟩
  · intro j
    apply sourceRGRawOneSource_exteriorField_of_values
    intro Y
    exact ⟨fun _ α x π => T.sourceFieldDifference_comp j Y α x π,
      fun _ α x h => T.sourceFieldDifference_eq_zero_of_unbalanced j Y α x
        (fun hBalance => h ((jetKernelOneStep_balanced_iff_charge α).mp hBalance))⟩
  · intro j
    obtain ⟨ε, hε, hEnv⟩ := (hRun j).2
    let m := hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0
    have hm (i : HmsosSampledSourceCoefficient) : 0 ≤ m i := by
      unfold m hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity [(G j).scale_pos]
    let Gδ (t : ℂ) : SourceRGRawKernel := δ j (t • direction)
    have hBaseZero : Gδ 0 = fun _ _ _ => 0 := by
      simp only [Gδ, δ, zero_smul, sourceRGSourceFieldDifference_zero _ _ _ _ _ hZero]
    have hMass := hmsosSampledSource_derivative_summable_of_valueEnvelope
      Gδ hε m hm hBaseZero hEnv
    exact hMass

end TiltedIsing.Impl.RG
