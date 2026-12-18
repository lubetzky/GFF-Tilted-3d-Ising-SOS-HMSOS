-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksF54Shift
import Mathlib.Tactic

/-! # The ordinary sampled S5 tail in the canonical recursion -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference

/-- The trimmed irrelevant part after absorbing the current scalar.
The sampling kernel and the scale are the ones in the S5 history. -/
@[expose] noncomputable def o4SampledCenteredIrrelevant
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (j : ℕ) : JetKernel D.shell.p :=
  letI := jetF54SamplingKernel D
  let X := o4SampledHistory D V j
  (X.pretrim.normalize (1 + (X.z : ℂ))).trim D.shell j

/-- The quartic endpoint in the same normalized input as the irrelevant part. -/
@[expose] noncomputable def o4SampledCenteredQuartic
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (j : ℕ) : ℂ :=
  let X := o4SampledHistory D V j
  ((X.pretrim.normalize (1 + (X.z : ℂ))).localReadout (infraredScale D.shell j)).quartic

/-- The pairing of the actual absorbed S5 shell at its absolute index. -/
@[expose] noncomputable def o4SampledAbsorbedPairing
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (j : ℕ) :
    JetKernelOneStepPairingData D.shell.p :=
  let X := o4SampledHistory D V j
  sourceRGShellPairing D (criticalAbsorbedShell D j X.previousZ X.z true)

set_option backward.isDefEq.respectTransparency false in
private theorem o4CanonicalIntegration_at_constPairing
    {p : Fin 2 → ℝ × ℝ} (G : ℕ → JetKernelOneStepPairingData p)
    (j : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun _ => G j)).integration j V =
      (jetKernelCanonicalIntegration G).integration j V := by
  have hSelf : (jetKernelCanonicalIntegration (fun _ => G j)).selfPart j V =
      (jetKernelCanonicalIntegration G).selfPart j V := by
    unfold JetKernelIntegration.selfPart
    apply congrArg JetKernel.tsum
    funext d
    change JetKernel.oneStepCanonicalSelf (G j) d V = JetKernel.oneStepCanonicalSelf (G j) d V
    rfl
  have hBranch : (jetKernelCanonicalIntegration (fun _ => G j)).branchingPart j V =
      (jetKernelCanonicalIntegration G).branchingPart j V := by
    unfold JetKernelIntegration.branchingPart
    apply congrArg JetKernel.tsum
    funext r
    apply congrArg JetKernel.tsum
    funext d
    change (JetKernel.oneStepColorContraction (G j) (r+2) d (fun _ => V)).smul _ =
      (JetKernel.oneStepColorContraction (G j) (r+2) d (fun _ => V)).smul _
    rfl
  simp only [JetKernelIntegration.integration,hSelf,hBranch]

set_option backward.isDefEq.respectTransparency false in
/-- The current pairing integrates the normalized quartic and remainder.
Trimming its output spends the scalar ratio indexed by the next shell. -/
private theorem o4SampledCenteredIrrelevant_succ
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) {j : ℕ} (hj : j ≠ 0) :
    letI := jetF54SamplingKernel D
    let Q := JetKernel.localize D.shell.p (infraredScale D.shell j)
      ⟨0,0,o4SampledCenteredQuartic D V j⟩
    let R := o4SampledCenteredIrrelevant D V j
    let ζ := 1 + ((o4SampledHistory D V (j+1)).z : ℂ)
    o4SampledCenteredIrrelevant D V (j+1) =
      (((jetKernelCanonicalIntegration (o4SampledAbsorbedPairing D V)).integration j
        (Q.add R)).normalize ζ).trim D.shell (j+1) := by
  letI := jetF54SamplingKernel D
  intro Q R ζ
  change (((o4SampledHistory D V (j+1)).pretrim).normalize ζ).trim D.shell (j+1) = _
  have hOutput : (o4SampledHistory D V (j+1)).pretrim =
      (jetKernelCanonicalIntegration (fun _ => o4SampledAbsorbedPairing D V j)).integration j
        (Q.add R) := by
    simp only [o4SampledHistory, if_neg hj, Q, R, o4SampledCenteredQuartic,
      o4SampledCenteredIrrelevant, o4SampledAbsorbedPairing]
  exact congrArg (fun K : JetKernel D.shell.p => (K.normalize ζ).trim D.shell (j+1))
    (hOutput.trans (o4CanonicalIntegration_at_constPairing (o4SampledAbsorbedPairing D V) j (Q.add R)))

/-- Starting from the actual shell-one remainder, the entire sampled
S5 tail is the independently initialized flow. The normalization
on a restart step belongs to the output of that step. This identification
uses the same covariance and entrywise quartic at every shell. -/
theorem o4SampledCenteredIrrelevant_eq_restartedFlow
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (n : ℕ) :
    letI := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration (fun i => o4SampledAbsorbedPairing D V (1+i))
    let D' := jetPropagatorMarkShiftShell D.shell 1
    let H : JetKernelPrescribedHistory :=
      ⟨fun i => ⟨0,0,o4SampledCenteredQuartic D V (1+i)⟩,
        fun i => 1 + ((o4SampledHistory D V (1+(i+1))).z : ℂ)⟩
    jetFlowFromWithSampling G D' H (o4SampledCenteredIrrelevant D V 1) n =
      o4SampledCenteredIrrelevant D V (1+n) := by
  letI := jetF54SamplingKernel D
  intro G D' H
  induction n with
  | zero => rfl
  | succ n ih =>
    have hj : 1+n ≠ 0 := by omega
    have ht (K : JetKernel D.shell.p) :
        K.trim D' (n+1) = K.trim D.shell (1+(n+1)) :=
      jetPropagatorMarkShiftShell_trim_of_kernel K D.shell 1 (n+1)
        (jetF54SamplingKernel_shift D D.shell 1 (n+1))
    simp only [jetFlowFromWithSampling, ih, ht]
    have hs : infraredScale D' n = infraredScale D.shell (1+n) :=
      jetPropagatorMarkShiftShell_scale D.shell 1 n
    rw [hs, show ∀ K, G.integration n K =
        (jetKernelCanonicalIntegration (o4SampledAbsorbedPairing D V)).integration (1+n) K from
      jetPropagatorMarkShift_integration _ 1 n]
    exact (o4SampledCenteredIrrelevant_succ D V hj).symm

end TiltedIsing.Impl.RG
