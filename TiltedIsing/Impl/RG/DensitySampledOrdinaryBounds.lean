-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4BulkOneNorm
import TiltedIsing.Impl.RG.JetKernelHistoryFlowBounds

/-! # All-depth sampled ordinary input bound for the restored C.3 prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open scoped ENNReal

/-- The C.3 full ordinary input stays in the finite-history flow ball
with its actual irrelevant UV seed. The prescribed quartics and field
ratios are those of the same C.3 history. -/
theorem packet8Density_sampledBulk_normAt_le_of_flowBounds
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
    (C : JetFlowConstants) (ε A : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀)
    (hA : 0 ≤ A) (hAε : A ≤ 3 * C.cS * ε) :
    let z := packet7C3SelectedNativeRatios D g
    let H := packet7C3NativeOrdinaryHistory D g
    let U := packet7C3SampledOrdinarySeed D (ν g) (1 + z 0)
    let pair j := sourceRGShellPairing D (criticalComplexShells D z true j)
    U.normAt C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal A →
    (∀ j, Nonempty (JetKernelTreeShellControl (pair j) C.κ
      (infraredScale D.shell j) C.c₁ C.cΓ)) →
    (∀ j (K : JetKernel D.shell.p),
      let _ : JetSamplingKernel := coefficientRgReferenceSampler
      (K.trim D.shell (j + 1)).normAt C.κ C.ρ (infraredScale D.shell (j + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D.shell j)) →
    (∀ j, ‖H.normalization j - 1‖ ≤ ε) →
    (∀ j, ((H.localCoefficients j).magnitude : ℝ) ≤ ε) →
    (C.c₁ / C.cΓ) * C.inputRadius ≤ 1 →
    ∀ j, (bulk D ν g j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal C.inputRadius := by
  classical
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  intro z H U pair hInit hShell hTrim hRatio hLocal hBranch j
  have hI := packet7C3SampledOrdinarySeed_isIrrelevant D (ν g) (1 + z 0)
  have hFlow := jetFlowFrom_norm_bound_of_shellControl C pair D.shell H U j ε A hε hεC
    hA hAε hI hInit (fun k _ => (hShell k).some)
    (fun k _ => coefficientRgReferenceSampler_valid D (k + 1))
    (fun k _ => hTrim k) (fun k _ => hRatio k) (fun k _ => hLocal k)
    hBranch j (Nat.le_succ j)
  have hEq := jetFlowFrom_eq_irrelevantFlowWithSampling
    (jetKernelCanonicalIntegration pair) D.shell H U j
  rw [hI.trim_eq] at hEq
  rw [hEq] at hFlow
  rw [bulk_eq_flowInput_reference]
  change ((JetKernel.localize D.shell.p (infraredScale D.shell j)
      (H.localCoefficients j)).add
    ((jetKernelCanonicalIntegration pair).irrelevantFlow D.shell H U j)).normAt
    C.κ C.ρ (infraredScale D.shell j) ≤ _
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hLocalNorm := (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ _ hs
    (H.localCoefficients j)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal j) hL))
  refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans ((add_le_add hLocalNorm hFlow).trans ?_)
  change ENNReal.ofReal (C.CLoc * ε) +
    ENNReal.ofReal (jetFlowDecay ^ j * A + C.C₁ * (C.CLoc * ε) ^ 2) ≤ _
  have hDecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hDecayOne : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hTrimNonneg : 0 ≤ C.cR := by
    unfold JetFlowConstants.cR
    positivity [C.cS_pos, C.mom₁_pos]
  have hForcing : 0 ≤ C.C₁ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hTrimNonneg)
      (div_nonneg C.c₁_pos.le C.cΓ_pos.le)) (sub_nonneg.mpr hDecayOne.le)
  rw [← ENNReal.ofReal_add (mul_nonneg hL hε) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [add_assoc] using jetFlowConstants_input_norm_radius C ε A hε hεC hA hAε j

end TiltedIsing.Impl.Reference.Packet7R1
