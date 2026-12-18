-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsAction
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
import Mathlib.Tactic

/-! # Cold ordinary input bounds for the native source shells -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Transfer
open scoped ENNReal

private theorem packetFive_sampledInput_of_preabsorption
    {D : AdaptedInfraredCutoffData} (C : JetFlowConstants)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (e δ : ℝ) (hδ : 0 ≤ δ) (j : ℕ)
    (hFlow : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H j e δ)
    (hSeed : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ))
    (hShell : ∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (g k)) :
    (sourceRGSampledSourceFreeInput D g H V j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (C.CLoc * e + jetKernelTreePreabsorptionMajorant C e δ j) := by
  let sampler := jetF54SamplingKernel D
  have hInitial : (∑' _ : Unit, (@JetKernel.trim sampler _ V D.shell 0).normAt C.κ C.ρ
      (infraredScale D.shell 0)) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hSeed
  obtain ⟨hSum, hMass⟩ := sampledInput_eq_and_bound_of_flow D g H V C j e δ hδ hFlow hInitial
    (fun k _ => (hShell k).1.2) j le_rfl
  rw [← hSum]
  exact (JetKernel.tsum_normAt_le _ _ _ _).trans hMass

private theorem packetFive_preabsorption_linear_cap (C : JetFlowConstants)
    {e δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ e) (he₀ : e ≤ C.ε₀) (he₁ : e ≤ 1) (j : ℕ) :
    C.CLoc * e + jetKernelTreePreabsorptionMajorant C e δ j ≤
      (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2) * e := by
  have hDecay : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    exact div_nonneg (by positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos])
      (sub_nonneg.mpr hDecay.le)
  have hMajorant := (jetKernelTreeUnabsorbedMajorant_le_majorant C e δ hδ j).trans
    (jetKernelTreeScalarMajorant_bound C e δ hδ hδε he₀ j)
  change jetKernelTreePreabsorptionMajorant C e δ j ≤ _ at hMajorant
  have hInit : jetFlowDecay ^ j * (3 * C.cS * δ) ≤ 3 * C.cS * e :=
    (mul_le_of_le_one_left (by positivity [C.cS_pos])
      (pow_le_one₀ (Real.rpow_nonneg (by norm_num) _) hDecay.le)).trans
      (mul_le_mul_of_nonneg_left hδε (by positivity [C.cS_pos]))
  have hSq : e ^ 2 ≤ e := by nlinarith [hδ.trans hδε]
  have hQuad := mul_le_mul_of_nonneg_left hSq (mul_nonneg h₁ (sq_nonneg C.CLoc))
  nlinarith only [hMajorant, hInit, hQuad]

/-- The actual sampled source-free input has a linear cap uniform in
depth. The bound continues to tend to zero with the size of the matched
history and initial trim, as needed by the ordinary and marked mass
recurrences (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGSourceFreeInput_uniformCap_of_smallHistory
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
      (e δ : ℝ), 0 ≤ δ → δ ≤ e → e ≤ r →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
    (∀ j, ‖H.normalization j - 1‖ ≤ e) →
    (∀ j, (H.localCoefficients j).magnitude ≤ e) →
    ∀ j, (sourceRGSourceFreeInput D g H V j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (B * e) := by
  obtain ⟨r₀, hr₀, hrC, hFlow⟩ := referencePlanar_preabsorption_smallness C
  let B := C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2
  have hC₁ : 0 ≤ C.C₁ := by
    dsimp [JetFlowConstants.C₁]
    apply div_nonneg
    · dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos]
    · exact sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hB : 0 < B := by dsimp only [B, JetFlowConstants.CLoc]; positivity [C.cS_pos]
  refine ⟨min r₀ 1, B, lt_min hr₀ one_pos, hB, ?_⟩
  intro D g H V e δ hδ hδε he hSeed hShell hNorm hLocal j
  have he' := he.trans (min_le_left _ _)
  have he₀ := he'.trans hrC
  have he96 : e ≤ 1 / 96 := he₀.trans (C.epsilon_le.trans (min_le_left _ _))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have h : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H j e δ := by
    refine ⟨hδε, he₀, ?_, fun k _ => hNorm k,
      referencePlanar_markedTree_normalization_reserve C H j e he₀ (fun k _ => hNorm k),
      ?_, fun k _ => hLocal k, fun k _ => hFlow e δ hδ hδε he' k⟩
    · intro k _
      exact (hShell k).1.2.some.oneStepEstimate C.ρ e (H.normalization k) hρ he96
    · intro k _ K
      rw [← infraredScale_succ, ← lastMode_commonF54Trim_eq_on_chart]
      exact @JetFlowCalculusBounds.trim_bound lastMode_commonF54SamplingKernel C hC D.shell k
        ((lastMode_commonF54SamplingKernel_eq_on_chart D (k + 1)).2.2.mpr
          (jetF54SamplingKernel_valid D (k + 1))) D.shell.p K
  have hMass := packetFive_sampledInput_of_preabsorption C g H V e δ hδ j h hSeed hShell
  exact hMass.trans (ENNReal.ofReal_le_ofReal
    (packetFive_preabsorption_linear_cap C hδ hδε he₀ (he.trans (min_le_right _ _)) j))

namespace Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The smallness of the actual prescription follows from the scalar
and quartic estimates on the matching output. The outer units divide
the constant quadratic coefficient by two (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem prescription_caps_of_matched
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ ρ C r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hH : T.history = M.flow.history) (hZ : T.normalization.Z = M.referenceNormalization)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hM : M.UniformBounds C r) (j : ℕ) :
    ‖T.prescription.normalization j - 1‖ ≤ C * M.dBeta ^ 2 ∧
      (T.prescription.localCoefficients j).magnitude ≤ 2 * C * M.dBeta := by
  constructor
  · change ‖1 + (T.normalization.z (j + 1) : ℂ) - 1‖ ≤ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact T.scalar_cap_of_matched M hZ hM (j + 1)
  have hDecay : ((2 : ℝ) ^ (-r)) ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hr))
  have h := (hM.2.1 j).trans (mul_le_of_le_one_right (mul_nonneg hC M.dBeta_pos.le) hDecay)
  have hq₀ := norm_nonneg (M.flow.history.q j).1
  have hq : ‖M.flow.history.q j‖ ≤ C * M.dBeta := by
    change criticalFlowQuadraticCoefficientNorm (M.flow.history.q j) ≤ _
    linarith only [h, abs_nonneg (M.flow.history.lambda (j + 1) - M.flow.history.lambda j),
      abs_nonneg (M.flow.history.lambda j - M.flow.lambdaLimit)]
  have hQuartic : |M.flow.history.lambda j| ≤ 2 * C * M.dBeta := by
    have hdiff : |M.flow.history.lambda j - M.flow.lambdaLimit| ≤ C * M.dBeta := by
      unfold criticalFlowQuadraticCoefficientNorm at h
      linarith only [h, hq₀.trans (le_max_left _ ‖(M.flow.history.q j).2‖),
        abs_nonneg (M.flow.history.lambda (j + 1) - M.flow.history.lambda j)]
    calc
      _ ≤ |M.flow.history.lambda j - M.flow.lambdaLimit| + |M.flow.lambdaLimit| := by
        simpa only [sub_add_cancel] using abs_add_le
          (M.flow.history.lambda j - M.flow.lambdaLimit) M.flow.lambdaLimit
      _ ≤ _ := by linarith only [hdiff, hM.2.2.1]
  let e := 2 * C * M.dBeta
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num) hC) M.dBeta_pos.le
  have hqe : ‖M.flow.history.q j‖ ≤ e :=
    hq.trans (by dsimp only [e]; nlinarith only [mul_nonneg hC M.dBeta_pos.le])
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (T.history.q j).1 w / 2), (fun w i => (T.history.q j).2 (w, i)),
      (T.history.lambda j : ℂ))).trans
  change max ‖fun w => (T.history.q j).1 w / 2‖
    (max ‖fun w i => (T.history.q j).2 (w, i)‖ ‖(T.history.lambda j : ℂ)‖) ≤ e
  rw [hH]
  refine max_le ((pi_norm_le_iff_of_nonneg he).mpr fun w => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg he).mpr fun w => (pi_norm_le_iff_of_nonneg he).mpr fun a => ?_) ?_)
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hqe))
  · exact (norm_le_pi_norm _ (w, a)).trans ((norm_snd_le _).trans hqe)
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hQuartic

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
