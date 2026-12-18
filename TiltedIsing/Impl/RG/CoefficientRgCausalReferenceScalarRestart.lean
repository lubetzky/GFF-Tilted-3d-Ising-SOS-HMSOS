-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTrimmedPrefix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # The fully marked seed after the two affected reference operations

Changing the scalar at `k + 1` changes normalization at `k` and the
propagator at `k + 1`. The seed sent to the suffix begins at `k + 2`
and has its quadratic activity bound on a fixed scalar disc
(the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Metric

/-- The unrescaled pure reference output uses the same prescribed
prefix with the full ratio history, since its last ratio is absorbed
only after this integration. -/
theorem coefficientRgReferenceUnrescaled_eq_flowInput
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k + 1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j =
      G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro H G
  let Z := JetKernel.zero D.shell.p
  let P : JetKernelPrescribedHistory :=
    ⟨H.localCoefficients, fun k => if k < j then 1 + z (k + 1) else 1⟩
  have hP : G.irrelevantFlow D.shell P Z j = G.irrelevantFlow D.shell H Z j :=
    canonicalIrrelevantFlow_congr_prefix D.shell Z j (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k hk => by simp only [P, H, ite_eq_left hk])
  have hLoc :
      (fun k => (⟨fun w => ((criticalComplexPureHistory l).q k).1 w / 2,
        ((criticalComplexPureHistory l).q k).2, (criticalComplexPureHistory l).lambda k⟩ :
        JetLocalCoefficients)) = H.localCoefficients := by
    funext k
    simp [H, criticalComplexPureHistory, Pi.zero_def]
  unfold criticalComplexCanonicalUnrescaled JetKernelIntegration.flowInput
  rw [hLoc]
  exact congrArg (fun I => G.integration j
    ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add I)) hP

/-- The actual seed at scale `k + 2`, after both operations touched by
the scalar mark, has an analytic chart and a quadratic tangent
bound. The Cauchy radius is uniform in the chart and restart scale. -/
theorem coefficientRgReferenceScalarRestart_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀) (hl : ∀ h ≤ k + 1, ‖l h‖ ≤ e)
    (hz : ∀ h ≤ k + 2, h ≠ k + 1 → ‖z h‖ < 1 / 96)
    (hS : ∀ u : ℂ, ‖u‖ < 1 / 96 → ∀ h ≤ k + 1, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (Function.update z (k + 1) u) true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let J (u : ℂ) :=
      ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) (JetKernel.zero D.shell.p)
        (Function.update z (k + 1) u) true (k + 1)).normalize (1 + z (k + 2))).trim D.shell (k + 2)
    let B := C.C₁ * (C.CLoc * e) ^ 2
    ∃ F : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell (k + 2),
      AnalyticOnNhd ℂ F (ball (0 : ℂ) (1 / 96)) ∧
      (∀ u ∈ ball (0 : ℂ) (1 / 96), (F u).val = J u ∧ ‖F u‖ ≤ B) ∧
      ∀ u : ℂ, ‖u‖ ≤ 1 / 192 → ‖deriv F u‖ ≤ 384 * B := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro J B
  let z' (u : ℂ) := Function.update z (k + 1) u
  have hz' (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1 / 96)) (h : ℕ) (hh : h ≤ k + 1 + 1) :
      AnalyticAt ℂ (fun t => z' t h) u ∧ ‖z' u h‖ < 1 / 96 := by
    by_cases heq : h = k + 1
    · subst h
      simp only [z', Function.update_self]
      exact ⟨analyticAt_id, mem_ball_zero_iff.mp hu⟩
    · simp only [z', Function.update_of_ne heq]
      exact ⟨analyticAt_const, hz h hh heq⟩
  obtain ⟨F, hF, hV⟩ := coefficientRgReferencePrefix_trimmed_analytic_of_shellControl
    C bounds D (fun _ => l) z' 0 (k + 1) e he heC
    (fun _ _ h hh => ⟨analyticAt_const, hl h hh⟩) hz'
    (fun u hu => hS u (mem_ball_zero_iff.mp hu)) (k + 2) le_rfl
  refine ⟨F, hF, fun u hu => ⟨?_, (hV u hu).2⟩, ?_⟩
  · rw [(hV u hu).1, JetKernelIntegration.irrelevantFlow_succ]
    unfold JetKernelIntegration.flowOutput J
    rw [coefficientRgReferenceUnrescaled_eq_flowInput]
    simp only [z', Function.update_of_ne (by omega : k + 1 + 1 ≠ k + 1)]
    rfl
  · intro u hu
    have hr : 0 < (1 / 384 : ℝ) := by norm_num
    have hsub : closedBall u (1 / 384) ⊆ ball (0 : ℂ) (1 / 96) := by
      intro t ht
      have hn := norm_add_le (t - u) u
      rw [sub_add_cancel, ← dist_eq_norm] at hn
      exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp ht])
    have hd := hF.differentiableOn.mono (closure_ball_subset_closedBall.trans hsub)
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl
      (fun t ht => (hV t (hsub (sphere_subset_closedBall ht))).2)
    exact hb.trans_eq (by ring)

end TiltedIsing.Impl.RG
