-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.CriticalFlowMatchingTrim
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
import Mathlib.Tactic

/-! # A common calculus with a prescribed source degree reserve -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- Choose the ordinary sampled calculus with a degree weight at least
as large as the separate marked-shell reserve requires. Only the Gram
constant used by the ordinary calculus is enlarged. The source
estimates can still use the original line and Gram costs. -/
theorem packetFive_sampledCalculus_of_degreeReserve :
    ∃ κMax > 0, ∀ (κ : {v : ℝ // 0 < v}), κ.val ≤ κMax →
    ∀ Ci Cg ρMin : ℝ, 0 < Ci → 0 < Cg → 0 ≤ ρMin →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = Ci ∧ Cg ≤ C.cΓ ∧ ρMin ≤ C.ρ ∧
        @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C := by
  obtain ⟨κMax, hκMax, hChoose⟩ := @jetFlow_choose_calculus_constants lastMode_commonF54SamplingKernel
  refine ⟨κMax, hκMax, ?_⟩
  intro κ hκ Ci Cg ρMin hCi hCg hρMin
  let Cg' := max Cg (ρMin ^ 2)
  have hCg' : 0 < Cg' := hCg.trans_le (le_max_left _ _)
  obtain ⟨C, hκC, hCiC, hCgC, hC⟩ := hChoose κ hκ Ci Cg' hCi hCg'
  have hs : ρMin ≤ Real.sqrt C.cΓ := by
    rw [hCgC]
    exact Real.le_sqrt_of_sq_le (le_max_right Cg (ρMin ^ 2))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have h := (div_le_iff₀ hρ).mp
    (show Real.sqrt C.cΓ / C.ρ ≤ 1 from by linarith only [C.gram_reserve])
  refine ⟨C, hκC, hCiC, ?_, hs.trans (by simpa only [one_mul] using h), hC⟩
  rw [hCgC]
  exact le_max_left _ _

/-- A small strong norm of the actual compensated endpoint pays the
initial trim for the ordinary sampled flow. The common coefficient is
fixed before the chart, matching parameters and temperature. -/
theorem packetFive_initialTrim_of_strongEndpoint :
    ∃ κMax > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κMax →
    ∃ A > 0, ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (ρ d : ℝ),
      0 < ρ → 0 ≤ d →
      V.normAt (2 * κ) (2 * ρ) (infraredScale D.shell 0) ≤ ENNReal.ofReal d →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
        κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (A * d) := by
  obtain ⟨κMax, hκMax, hTrim⟩ := physicalPacketFour_initialTrim_of_compensatorRemainder
  refine ⟨κMax, hκMax, ?_⟩
  intro κ hκ hκMax'
  obtain ⟨A, hA, hCap⟩ := hTrim κ hκ hκMax'
  refine ⟨A, hA, ?_⟩
  intro D V ρ d hρ hd hV
  have hComp : coefficientRgCompensatedInitialInteraction V 0 0 = V := by
    apply JetKernel.ext_value
    funext n a x
    simp [coefficientRgCompensatedInitialInteraction, JetKernel.add, coefficientRgCompensatingJet,
      JetKernel.localize, JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic,
      JetKernel.onsite]
  simpa only [hComp] using hCap D V 0 0 ρ d hρ hd hV

namespace Packet8NativeTrajectoryAt

/-- The ordinary UV correction supplies the strong native endpoint
norm from the same outer cold bound. This is the norm used for the
initial trim, before the ordinary running recurrence. -/
theorem compensated_norm_le_of_outerCold
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ ρ Ci Cg A : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
      κ (infraredScale T.outer.shell 0) Ci Cg)
    (hρ : 0 < ρ) (hTau : Real.sqrt Cg / ρ ≤ 1 / 128)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hsmall : (Ci / Cg) * (A * d) ≤ 1)
    (hOuter : T.outerInput.normAt κ ρ (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal (A * d)) :
    T.compensated.normAt κ ρ (infraredScale T.native.shell 0) ≤
      ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt Cg / ρ)^2) * A * d) := by
  have hBase := jetSharp_normalization_reserve 1 (by simp)
  simp only [norm_one, mul_one] at hBase
  have hReserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt Cg / ρ) ≤ 1 := by
    linarith only [hBase, hTau]
  have h := physicalNativeUVBulkKernel_normAt_le_of_outerNorm T.outer T.outerInput G
    hρ hReserve (mul_nonneg hA hd) hOuter hsmall
  have hScale : infraredScale (movingNativeChart T.outer).shell 0 = infraredScale T.native.shell 0 := rfl
  rw [hScale, ← mul_assoc] at h
  exact h

/-- On one causal matched endpoint, linear smallness of its initial
trim and the matching estimates give an arbitrarily small ordinary
cap on the same prescribed sampled history. The cold threshold
precedes the chart and every shell (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem sampledInputCap_of_coldMatch
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {Cs E u : ℝ} (hCs : 0 < Cs) (hE : 0 ≤ E) (hu : 0 < u) :
    ∃ d₀ > 0,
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
        C.κ C.ρ (infraredScale T.native.shell j) ≤ ENNReal.ofReal u := by
  obtain ⟨r₀, B, hr₀, hB, hCap⟩ := sourceRGSourceFreeInput_uniformCap_of_smallHistory C hC
  let b := 2 * Cs + E / (3 * C.cS)
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg hE (by positivity [C.cS_pos]))
  let d₀ := min 1 (min (r₀ / b) (u / (B * b)))
  have hd₀ : 0 < d₀ := lt_min one_pos (lt_min (div_pos hr₀ hb) (div_pos hu (mul_pos hB hb)))
  refine ⟨d₀, hd₀, ?_⟩
  intro F β x y hβ hx w d T κ ρ r M hr hd hdCold hMd hH hZ hM hSeed hShell j
  have hd₁ := hdCold.trans (min_le_left _ _ : d₀ ≤ 1)
  have hNum : E / (3 * C.cS) ≤ b := le_add_of_nonneg_left (by positivity : 0 ≤ 2 * Cs)
  have hBound : 2 * Cs ≤ b := le_add_of_nonneg_right (div_nonneg hE (by positivity [C.cS_pos]))
  have hδ : 0 ≤ b * d := mul_nonneg hb.le hd
  have hSmall : b * d ≤ r₀ := by
    have h := (le_div_iff₀ hb).mp (hdCold.trans ((min_le_right ..).trans (min_le_left ..)))
    rwa [mul_comm] at h
  have hU : B * (b * d) ≤ u := by
    have h := (le_div_iff₀ (mul_pos hB hb)).mp
      (hdCold.trans ((min_le_right ..).trans (min_le_right ..)))
    nlinarith only [h]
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
  exact (hCap T.native T.shells T.prescription T.compensated (b * d) (b * d) hδ le_rfl hSmall
    (hSeed.trans (ENNReal.ofReal_le_ofReal hInitial)) hShell hNorm hLocal j).trans
      (ENNReal.ofReal_le_ofReal hU)

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
