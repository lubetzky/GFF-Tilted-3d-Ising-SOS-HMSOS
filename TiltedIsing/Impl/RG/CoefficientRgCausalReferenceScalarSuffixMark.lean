-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRestart
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixDerivative
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
import Mathlib.Tactic

/-! # Geometric decay of an earlier scalar mark in the reference contractions

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The exact seed changes the crossing and the
propagator together. After these two operations, the remaining
contractions use the original sampled suffix.
-/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology

private theorem referenceScalarSuffix_irrelevantFlow_eq
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (D : InfraredShellData) (g g' : ℕ → JetKernelOneStepPairingData p)
    (P P' : JetKernelPrescribedHistory) (Z J : JetKernel p) (a n : ℕ)
    (hJ : (jetKernelCanonicalIntegration g').irrelevantFlow D P' Z a = J)
    (hL : P'.localCoefficients = P.localCoefficients)
    (hP : ∀ h, a ≤ h → P'.normalization h = P.normalization h)
    (hg : ∀ h, a ≤ h → g h = g' h) :
    (jetKernelCanonicalIntegration g').irrelevantFlow D P' Z (a + n) =
      jetFlowSampledSuffix (jetKernelCanonicalIntegration g) D P a J n := by
  induction n with
  | zero => exact hJ
  | succ n ih =>
    simp only [Nat.add_succ, JetKernelIntegration.irrelevantFlow_succ, JetKernelIntegration.flowOutput,
      JetKernelIntegration.flowInput, jetFlowSampledSuffix, ih, hL,
      hP _ (Nat.le_add_right _ _)]
    rw [jetKernelTree_integration_eq_of_shell_eq g g' (a + n) (hg _ (Nat.le_add_right _ _)).symm]

private theorem referenceScalarSuffix_beta_eq
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (u : ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let a := k + 2
    let j := a + n
    let z' := Function.update z (k + 1) u
    let g (b : ℕ → ℂ) (i : ℕ) := sourceRGShellPairing D (criticalComplexShells D b true i)
    let G := jetKernelCanonicalIntegration (g z)
    let G' := jetKernelCanonicalIntegration (g z')
    let P (b : ℕ → ℂ) : JetKernelPrescribedHistory := ⟨fun i => ⟨0, 0, l i⟩, fun i => 1 + b (i + 1)⟩
    let Z := JetKernel.zero D.shell.p
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) Z z' true (k + 1)
    let J := (U.normalize (1 + z (k + 2))).trim D.shell a
    let V := (JetKernel.localize D.shell.p (infraredScale D.shell j) ((P z).localCoefficients j)).add
      (jetFlowSampledSuffix G D.shell (P z) a J n)
    G'.betaKernel j ((P z').normalization j) (G'.flowInput D.shell (P z') Z j) =
      G.betaKernel j ((P z).normalization j) V := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro a j z' g G G' P Z U J V
  have hp (h : ℕ) (hh : a ≤ h) : (P z').normalization h = (P z).normalization h := by
    change 1 + z' (h + 1) = 1 + z (h + 1)
    rw [show z' (h + 1) = z (h + 1) from Function.update_of_ne (by dsimp [a] at hh; omega) _ _]
  have hg (h : ℕ) (hh : a ≤ h) : g z h = g z' h := by
    apply congrArg (sourceRGShellPairing D)
    funext w q
    rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [show z' h = z h from Function.update_of_ne (by dsimp [a] at hh; omega) _ _]
  have hJ : G'.irrelevantFlow D.shell (P z') Z a = J := by
    change G'.irrelevantFlow D.shell (P z') Z (k + 1 + 1) = _
    rw [G'.irrelevantFlow_succ, JetKernelIntegration.flowOutput]
    unfold J U
    rw [coefficientRgReferenceUnrescaled_eq_flowInput]
    have hz₂ : (P z').normalization (k + 1) = 1 + z (k + 2) := by
      change 1 + z' (k + 2) = _
      rw [show z' (k + 2) = z (k + 2) from Function.update_of_ne (by omega) _ _]
    rw [hz₂]
    rfl
  have hV : G'.flowInput D.shell (P z') Z j = V := congrArg
    ((JetKernel.localize D.shell.p (infraredScale D.shell j) ((P z).localCoefficients j)).add)
    (referenceScalarSuffix_irrelevantFlow_eq D.shell (g z) (g z') (P z) (P z') Z J a n hJ rfl hp hg)
  have hj : a ≤ j := Nat.le_add_right _ _
  rw [hV, hp j hj, ← G'.integration_sub_input, ← G.integration_sub_input,
    jetKernelTree_integration_eq_of_shell_eq (g z) (g z') j (hg j hj).symm]

/-- On the actual pure reference flow, an earlier scalar-coordinate
derivative of the signed contracted readout is quadratic in the
activity and decays over the number of shells after the marked seed. -/
theorem coefficientRgReferenceScalarSuffixMark_hasDerivAt_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀) (hl : ∀ h ≤ k + 2 + n, ‖l h‖ ≤ e)
    (hz : ∀ h ≤ k + 2 + n + 1, h ≠ k + 1 → ‖z h‖ ≤ C.ε₀)
    (hseed : C.C₁ * (C.CLoc * e) ^ 2 ≤ 3 * C.cS * C.ε₀)
    (hS : ∀ u : ℂ, ‖u‖ < 1 / 96 → ∀ h ≤ k + 1, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (Function.update z (k + 1) u) true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ))
    (hT : ∀ h ≤ n, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true (k + 2 + h)))
      C.κ (infraredScale D.shell (k + 2 + h)) C.c₁ C.cΓ))
    (t : ℂ) (ht : ‖t‖ ≤ 1 / 192) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let j := k + 2 + n
    let z' (u : ℂ) := Function.update z (k + 1) u
    let G (u : ℂ) := sourceRGIntegration D (criticalComplexShells D (z' u) true)
    let H (u : ℂ) : JetKernelPrescribedHistory :=
      ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z' u (h + 1)⟩
    let V (u : ℂ) := (G u).flowInput D.shell (H u) (JetKernel.zero D.shell.p) j
    ∃ v : JetFlowLocalVector,
      HasDerivAt (fun u => jetFlowLocalEncode
        (((G u).betaKernel j ((H u).normalization j) (V u)).localReadout (infraredScale D.shell (j + 1))))
        v t ∧ ‖v‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * (384 * (C.C₁ * (C.CLoc * e) ^ 2)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro j z' G H V
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let P : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z (h + 1)⟩
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  obtain ⟨F, hF, heF, hdF⟩ := coefficientRgReferenceScalarRestart_analytic_of_shellControl
    C bounds D l z k e he heC (fun h hh => hl h (by omega))
    (fun h hh hne => ((hz h (by omega) hne).trans hrad).trans_lt (by norm_num)) hS
  have ht' : t ∈ ball (0 : ℂ) (1 / 96) :=
    mem_ball_zero_iff.mpr (ht.trans_lt (by norm_num))
  obtain ⟨v, hv, hb⟩ := coefficientRgReferenceSuffix_hasDerivAt_of_shellControl C bounds D g P (k + 2) n
    F (deriv F t) t (hF t ht').differentiableAt.hasDerivAt ((heF t ht').2.trans hseed)
    (fun h hh => by
      simpa [P, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using
        (hl (k + 2 + h) (by omega)).trans heC)
    (fun h hh => by simpa only [P, add_sub_cancel_left] using hz (k + 2 + h + 1) (by omega) (by omega))
    hT
  refine ⟨v, hv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ht'] with u hu
    rw [(heF u hu).1]
    exact congrArg (fun K : JetKernel D.shell.p => jetFlowLocalEncode
      (K.localReadout (infraredScale D.shell (j + 1))))
      (referenceScalarSuffix_beta_eq D l z k n u)
  · have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    obtain ⟨hM, _, _, _, _⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
    exact hb.trans (mul_le_mul_of_nonneg_left (hdF t ht) (mul_nonneg hM.le (pow_nonneg hq n)))

end TiltedIsing.Impl.RG
