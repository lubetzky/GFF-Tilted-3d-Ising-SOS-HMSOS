-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceQuarticRestart
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixDerivative
import Mathlib.Tactic

/-! # Propagation of a quartic-coordinate mark

After shell `k`, the prescribed local activities and normalizations
are identical along the marked path. Short memory therefore holds for the tangent coming from the single changed seed
(the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Metric

/-- The actual contracted readout after a nonterminal quartic mark has
one activity factor and the geometric decay across the suffix. -/
theorem coefficientRgReferenceQuarticSuffix_hasDerivAt_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (e : ℝ)
    (he : 0 < e) (heC : 2 * e ≤ C.ε₀)
    (hl : ∀ h ≤ k + 1 + n, h ≠ k → ‖l h‖ ≤ e)
    (hz : ∀ h ≤ k + 1 + n + 1, ‖z h‖ ≤ C.ε₀)
    (hseed : C.C₁ * (C.CLoc * (2 * e)) ^ 2 ≤ 3 * C.cS * C.ε₀)
    (hS : ∀ h ≤ k + 1 + n, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ))
    (t : ℂ) (ht : ‖t‖ ≤ e) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let j := k + 1 + n
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H (u : ℂ) : JetKernelPrescribedHistory :=
      ⟨fun h => ⟨0, 0, Function.update l k u h⟩, fun h => 1 + z (h + 1)⟩
    let V (u : ℂ) := G.flowInput D.shell (H u) (JetKernel.zero D.shell.p) j
    ∃ v : JetFlowLocalVector,
      HasDerivAt (fun u => jetFlowLocalEncode
        ((G.betaKernel j ((H u).normalization j) (V u)).localReadout (infraredScale D.shell (j + 1))))
        v t ∧
      ‖v‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * ((8 * (C.C₁ * C.CLoc ^ 2)) * e) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro j G H V
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let P : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z (h + 1)⟩
  let Z := JetKernel.zero D.shell.p
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  obtain ⟨F, hF, heF, hdF⟩ := coefficientRgReferenceQuarticRestart_analytic_of_shellControl
    C bounds D l z k e he heC (fun h hh => hl h (by omega))
    (fun h hh => ((hz h (by omega)).trans hrad).trans_lt (by norm_num))
    (fun h hh => hS h (by omega))
  have ht' : t ∈ ball (0 : ℂ) (2 * e) := mem_ball_zero_iff.mpr (ht.trans_lt (by linarith))
  obtain ⟨v, hv, hb⟩ := coefficientRgReferenceSuffix_hasDerivAt_of_shellControl C bounds
    D g P (k + 1) n F (deriv F t) t (hF t ht').differentiableAt.hasDerivAt
    ((heF t ht').2.trans hseed)
    (fun h hh => by
      simpa [P, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using
        (hl (k + 1 + h) (by omega) (by omega)).trans (show e ≤ C.ε₀ by linarith))
    (fun h hh => by simpa only [P, add_sub_cancel_left] using hz (k + 1 + h + 1) (by omega))
    (fun h hh => hS (k + 1 + h) (by omega))
  have hlocal (u : ℂ) (i : ℕ) (hi : k + 1 ≤ i) : (H u).localCoefficients i = P.localCoefficients i := by
    simp only [H, P, Function.update_of_ne (by omega : i ≠ k)]
  have hsuffix (u : ℂ) (hu : u ∈ ball 0 (2 * e)) (i : ℕ) :
      G.irrelevantFlow D.shell (H u) Z (k + 1 + i) =
        jetFlowSampledSuffix G D.shell P (k + 1) (F u).val i := by
    induction i with
    | zero => exact (heF u hu).1.symm
    | succ i ih =>
      simp only [Nat.add_succ, JetKernelIntegration.irrelevantFlow_succ,
        JetKernelIntegration.flowOutput, JetKernelIntegration.flowInput, jetFlowSampledSuffix,
        ih, hlocal u _ (Nat.le_add_right _ _)]
      rfl
  refine ⟨v, hv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ht'] with u hu
    rw [show V u = (JetKernel.localize D.shell.p (infraredScale D.shell j)
        (P.localCoefficients j)).add (jetFlowSampledSuffix G D.shell P (k + 1) (F u).val n) by
      unfold V JetKernelIntegration.flowInput
      rw [hlocal u j (Nat.le_add_right _ _), hsuffix u hu n]]
    rfl
  · have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    obtain ⟨hM, _, _, _, _⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
    exact hb.trans (mul_le_mul_of_nonneg_left (hdF t ht) (mul_nonneg hM.le (pow_nonneg hq n)))

end TiltedIsing.Impl.RG
