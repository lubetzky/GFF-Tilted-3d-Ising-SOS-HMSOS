-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledReserve

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- The ordinary prescribed input keeps its linear cold activity through
every shell. Choose the proportionality constant before the trajectory. -/
theorem sampledInput_linearBound_of_coldMatch
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {Cs E : ℝ} (hCs : 0 < Cs) (hE : 0 ≤ E) :
    ∃ d₀ > 0, ∃ Cbulk > 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d)
      {κ ρ r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
      0 ≤ r → 0 ≤ d → d ≤ d₀ → M.dBeta ≤ d →
      T.history = M.flow.history → T.normalization.Z = M.referenceNormalization →
      M.UniformBounds Cs r →
      (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
        C.κ C.ρ (infraredScale T.native.shell 0) ≤ ENNReal.ofReal (E * d) →
      (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j)) →
      ∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
        C.κ C.ρ (infraredScale T.native.shell j) ≤ ENNReal.ofReal (Cbulk * d) := by
  obtain ⟨r₀, B, hr₀, hB, hCap⟩ := sourceRGSourceFreeInput_uniformCap_of_smallHistory C hC
  let b := 2 * Cs + E / (3 * C.cS)
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg hE (by positivity [C.cS_pos]))
  let d₀ := min 1 (r₀ / b)
  have hd₀ : 0 < d₀ := lt_min one_pos (div_pos hr₀ hb)
  refine ⟨d₀, hd₀, B * b, mul_pos hB hb, ?_⟩
  intro F β x y hβ hx w d T κ ρ r M hr hd hdCold hMd hH hZ hM hSeed hShell j
  have hd₁ := hdCold.trans (min_le_left _ _ : d₀ ≤ 1)
  have hNum : E / (3 * C.cS) ≤ b := le_add_of_nonneg_left (by positivity : 0 ≤ 2 * Cs)
  have hBound : 2 * Cs ≤ b := le_add_of_nonneg_right (div_nonneg hE (by positivity [C.cS_pos]))
  have hδ : 0 ≤ b * d := mul_nonneg hb.le hd
  have hSmall : b * d ≤ r₀ := by
    have h := (le_div_iff₀ hb).mp (hdCold.trans (min_le_right ..))
    rwa [mul_comm] at h
  have hInitial : E * d ≤ 3 * C.cS * (b * d) := by
    have h := (div_le_iff₀ (by positivity [C.cS_pos] : 0 < 3 * C.cS)).mp hNum
    nlinarith only [mul_le_mul_of_nonneg_right h hd]
  have hHist (k : ℕ) := T.prescription_caps_of_matched M hH hZ hCs.le hr hM k
  have hNorm (k : ℕ) : ‖T.prescription.normalization k - 1‖ ≤ b * d := by
    refine (hHist k).1.trans ?_
    have hs : M.dBeta ^ 2 ≤ d :=
      (pow_le_pow_left₀ M.dBeta_pos.le hMd 2).trans (by nlinarith only [hd, hd₁])
    exact (mul_le_mul_of_nonneg_left hs hCs.le).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hBound, hCs.le]) hd)
  have hLocal (k : ℕ) : (T.prescription.localCoefficients k).magnitude ≤ b * d :=
    (hHist k).2.trans (mul_le_mul hBound hMd M.dBeta_pos.le hb.le)
  simpa only [mul_assoc] using
    hCap T.native T.shells T.prescription T.compensated (b * d) (b * d) hδ le_rfl hSmall
      (hSeed.trans (ENNReal.ofReal_le_ofReal hInitial)) hShell hNorm hLocal j

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
