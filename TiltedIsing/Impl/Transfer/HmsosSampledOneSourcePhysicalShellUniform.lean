-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredShellUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCausalJetsUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticColumnUniform
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # The centered source shell on the selected physical member -/

public section

namespace TiltedIsing.Impl.RG

/-- The actual normalized shell on a sufficiently small sampled chart
supplies the centered Gram and selected-line estimates. The spatial
exponent may be required to lie below the common cutoff sampling cap.
All constants precede the temperature, the chart and the flow member
(§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledPhysicalCenteredShell_uniform_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I M η S : ℝ, 0 < I ∧ 0 < M ∧ 0 < η ∧ 0 < S ∧
    ∀ κCap > 0,
    ∃ κ c₁ cΓ C : ℝ, 0 < κ ∧ κ ≤ κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧
          (D.shell.dStar : ℝ) ≤ 1 ∧
          ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
            O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ η →
            ∀ j,
              ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi ∧
              SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) ∧
              Nonempty (HmsosSampledCenteredSourceShell D j
                (sourceRGPairing D O.normalizedShells j) κ c₁ cΓ C (4 * I)) := by
  obtain ⟨I, M, η, S, A, T, hI, hM, hη, hS, hA, hT, hjets⟩ :=
    hmsosSampledPhysicalCausalJets_uniform_of_supportBound B hB
  refine ⟨I, M, η, S, hI, hM, hη, hS, ?_⟩
  intro κCap hCap
  obtain ⟨κ, c₁, cΓ, C, hκ, hκCap, hc₁, hcΓ, hC, hShell⟩ :=
    hmsosSampledCenteredSourceShell_uniform_of_jets hI hA hT hCap
  refine ⟨κ, c₁, cΓ, C, hκ, hκCap, hc₁, hcΓ, hC, ?_⟩
  intro w F hchart hSupport hScale y D hPhysical
  obtain ⟨hinv, hforward, hcut, htest, hG⟩ := hjets w F hchart hSupport hScale y D hPhysical
  refine ⟨hinv, hforward, hcut, ?_⟩
  intro κFlow ρFlow K O hflow hnorm hsmall j
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  have hz (k : ℕ) : |R.z k| ≤ η := by
    cases k with
    | zero => rw [R.z_zero, abs_zero]; exact hη.le
    | succ k =>
      have hratio : O.referenceNormalization (k + 1) / O.referenceNormalization k - 1 =
          R.z (k + 1) := hnorm.ratio_eq_scalarJet k
      rw [← hratio]
      exact (hnorm.2.2 k).trans hsmall
  obtain ⟨_, _, _, _, _, hhistory, _, _, hshell, _, _⟩ := hflow
  have hshell' : O.normalizedShells =
      criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
        R.z R.Z false := by
    dsimp only [R]
    rw [hhistory]
    exact hshell
  have hG' := hG R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) j (fun k _ => hz k)
  dsimp only at hG'
  rw [← hshell'] at hG'
  have hI' : ‖jetAdaptedMomentumInverse D‖ ≤ 2 * I :=
    (jetAdaptedMomentumInverse_norm_le D).trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
  have hmargin :
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) ≤ Real.pi / 2 := by
    calc
      _ ≤ (2 * I) * (4 * (D.shell.dStar : ℝ)) :=
        mul_le_mul hI' (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j) (by norm_num))
          (mul_nonneg (by norm_num)
            (div_nonneg D.shell.dStar.property.le (by positivity) : 0 ≤ infraredScale D.shell j))
          (mul_nonneg (by norm_num) hI.le)
      _ = ((16 * I) * (D.shell.dStar : ℝ)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right htest (by norm_num)
  obtain ⟨shell⟩ := hShell D j (O.normalizedShells j) hinv hcut
    (fun v => (hG' v).1) (fun v => (hG' v).2.1) (fun v => (hG' v).2.2)
  have hBounds : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) :=
    ⟨⟨fun v => (hG' v).2.1, ⟨shell.control⟩⟩, fun v n => (hG' v).1.of_le (by simp)⟩
  refine ⟨hmargin.trans_lt (half_lt_self Real.pi_pos), hBounds, ⟨shell⟩⟩

end TiltedIsing.Impl.RG
