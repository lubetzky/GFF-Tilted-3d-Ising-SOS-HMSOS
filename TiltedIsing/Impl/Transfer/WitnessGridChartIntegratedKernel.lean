-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartBulkSeries
public import TiltedIsing.Impl.Transfer.WitnessGridChartCarry
import Mathlib.Tactic

/-! # Identifying the projected shell with the actual prescribed bulk step -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

private theorem witnessGridCanonicalSeries_carry
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : JetKernel p) (ζ : ℂ) :
    JetKernel.tsum (fun d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} =>
      witnessGridShellDatum g V ζ 0 d.val) = V.normalize ζ := by
  simp_rw [witnessGridShellDatum_unary]
  rw [← JetKernel.normalize_tsum, witnessGridPairlessCarry_eq]

private theorem shellSeries_eq_integration
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    (g : JetKernelOneStepPairingData p) (V : JetKernel p) (ζ : ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : (∑' r, ∑' d, (witnessGridShellDatum g V ζ r d).normAt κ ρ s) < ⊤) :
    JetKernel.tsum (fun r => JetKernel.tsum (witnessGridShellDatum g V ζ r)) =
      ((jetKernelCanonicalIntegration (fun _ => g)).integration 0 V).normalize ζ := by
  rw [witnessGridCanonicalSeries_split g V ζ κ ρ s hρ hs hB,
    witnessGridCanonicalSeries_carry, JetKernelIntegration.integration,
    JetKernel.normalize_add, JetKernel.normalize_add]

private theorem canonicalIntegration_at_eq
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration g).integration j V =
      (jetKernelCanonicalIntegration (fun _ => g j)).integration 0 V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration]

private theorem sourceStep_eq_integration
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    (V : JetKernel D.shell.p) :
    sourceRGGaussianStep D g j V =
      ((jetKernelCanonicalIntegration (fun _ => sourceRGPairing D g j)).integration 0 V) := by
  rw [sourceRGGaussianStep, sourceRGIntegration, canonicalIntegration_at_eq, sourceRGPairing]

/-- The signed carry, self and branching series give the actual bulk
recursion at its prescribed input and field normalization. -/
theorem witnessGridCanonicalSeries_integratedKernel
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let V := sourceRGSourceFreeInput D g H V₀ j
    let B := witnessGridShellDatum (sourceRGPairing D g j) V (H.normalization j)
    (∑' r, ∑' d, (B r d).normAt κ ρ s) < ⊤ →
    JetKernel.tsum (fun r => JetKernel.tsum (B r)) =
      coefficientRgSampledIntegratedKernel D g H V₀ (j + 1) := by
  intro V B hB
  have hseries := shellSeries_eq_integration (sourceRGPairing D g j) V
    (H.normalization j) κ ρ s hρ hs hB
  exact hseries.trans ((congrArg (JetKernel.normalize (H.normalization j))
    (sourceStep_eq_integration D g j V).symm).trans (sourceRGIntegratedKernel_succ D g H V₀ j).symm)

end TiltedIsing.Impl.Transfer
