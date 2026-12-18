-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedOrdinaryCap
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- The selected calculus bounds both ordinary representatives linearly in
the same cold parameter. The compensated seed and its physical trim may
have different coefficients. The cold ceiling precedes the trajectory. -/
theorem nativePrepared_allOrdinaryCaps_of_coldMatch_and_seedCaps
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {B S E : ℝ} (hB : 0 ≤ B) :
    ∃ d₀ M : ℝ, 0 < d₀ ∧ 0 < M ∧
    ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ {κ ρ r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
    0 ≤ r → flow.UniformBounds B r → flow.dBeta ≤ d → d ≤ d₀ →
    T.history = flow.flow.history → T.normalization.Z = flow.referenceNormalization →
    let D := T.native
    let V := T.compensated
    let s := infraredScale D.shell
    V.normAt (Real.sqrt 2 * C.κ) C.ρ (s 0) ≤ ENNReal.ofReal (S * d) →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (E * d) →
    SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    ∀ j, (PhysicalT2BulkHistory.input (movingNativeChart T.outer) V j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription V j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d) := by
  obtain ⟨a, Cbulk, ha, hCbulk, hCaps⟩ := nativePrepared_stoppedOrdinaryCaps_of_smallHistory C hC
  let L := max 1 (max S (max (2 * B) (E / (3 * C.cS))))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hLS : S ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hLB : 2 * B ≤ L :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hLE : E ≤ 3 * C.cS * L := by
    have h : E / (3 * C.cS) ≤ L :=
      (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
    simpa only [mul_comm] using (div_le_iff₀ (by positivity [C.cS_pos])).mp h
  refine ⟨min 1 (a / L), Cbulk * L, lt_min one_pos (div_pos ha hL), mul_pos hCbulk hL, ?_⟩
  intro F β x y hb hx w d T hMatch κ ρ r flow hr hFlow hDecay hCold hHistory hZ D V s hSeed hTrim hWide hShell j
  have hd := flow.dBeta_pos.trans_le hDecay
  have hd₁ : d ≤ 1 := hCold.trans (min_le_left ..)
  have hSmall : L * d ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (hCold.trans (min_le_right ..))
  have hHistoryAt (k : ℕ) := T.prescription_caps_of_matched flow hHistory hZ hB hr hFlow k
  have hRatio (k : ℕ) : ‖T.prescription.normalization k - 1‖ ≤ L * d := by
    have hsq : flow.dBeta ^ 2 ≤ d :=
      (pow_le_pow_left₀ flow.dBeta_pos.le hDecay 2).trans (by nlinarith only [hd.le, hd₁])
    exact (hHistoryAt k).1.trans ((mul_le_mul_of_nonneg_left hsq hB).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hLB, hB]) hd.le))
  have hLocal (k : ℕ) : (T.prescription.localCoefficients k).magnitude ≤ L * d :=
    (hHistoryAt k).2.trans (mul_le_mul hLB hDecay flow.dBeta_pos.le hL.le)
  have h := hCaps T hMatch j (L * d) (mul_nonneg hL.le hd.le) hSmall
    (hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLS hd.le)))
    (hTrim.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hLE hd.le).trans_eq (mul_assoc ..))))
    (fun _ => hWide) (fun k _ => hShell k) (fun k _ => hRatio k) (fun k _ => hLocal k) j le_rfl
  simpa only [mul_assoc] using h

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
