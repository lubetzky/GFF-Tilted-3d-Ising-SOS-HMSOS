-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTrimmedPrefix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Restart after a quartic-coordinate mark

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The quartic change enters one contracted step.
Cauchy's estimate in the sampled chart removes one activity factor
from the quadratic bound on the trimmed seed.
-/

public section

namespace TiltedIsing.Impl.RG

open Metric

/-- The trimmed seed at shell `k + 1` is analytic when only the
quartic at `k` varies. A circle of radius `e / 2` at every
`‖t‖ ≤ e` bounds its tangent by a constant times `e`. -/
theorem coefficientRgReferenceQuarticRestart_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k : ℕ) (e : ℝ)
    (he : 0 < e) (heC : 2 * e ≤ C.ε₀)
    (hl : ∀ h ≤ k, h ≠ k → ‖l h‖ ≤ e)
    (hz : ∀ h ≤ k + 1, ‖z h‖ < 1 / 96)
    (hS : ∀ h ≤ k, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H (u : ℂ) : JetKernelPrescribedHistory :=
      ⟨fun h => ⟨0, 0, Function.update l k u h⟩, fun h => 1 + z (h + 1)⟩
    let B := C.C₁ * (C.CLoc * (2 * e)) ^ 2
    ∃ F : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell (k + 1),
      AnalyticOnNhd ℂ F (ball 0 (2 * e)) ∧
      (∀ u ∈ ball 0 (2 * e),
        (F u).val = G.irrelevantFlow D.shell (H u) (JetKernel.zero D.shell.p) (k + 1) ∧ ‖F u‖ ≤ B) ∧
      ∀ t : ℂ, ‖t‖ ≤ e → ‖deriv F t‖ ≤ (8 * (C.C₁ * C.CLoc ^ 2)) * e := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro G H B
  have hl' (u : ℂ) (hu : u ∈ ball (0 : ℂ) (2 * e)) (h : ℕ) (hh : h ≤ k) :
      AnalyticAt ℂ (fun v => Function.update l k v h) u ∧ ‖Function.update l k u h‖ ≤ 2 * e := by
    by_cases heq : h = k
    · subst h
      simp only [Function.update_self]
      exact ⟨analyticAt_id, (mem_ball_zero_iff.mp hu).le⟩
    · simp only [Function.update_of_ne heq]
      exact ⟨analyticAt_const, (hl h hh heq).trans (by linarith)⟩
  obtain ⟨F, hF, hV⟩ := coefficientRgReferencePrefix_trimmed_analytic_of_shellControl
    C bounds D (fun u => Function.update l k u) (fun _ => z) 0 k (2 * e)
    (by positivity) heC hl' (fun _ _ h hh => ⟨analyticAt_const, hz h hh⟩)
    (fun _ _ => hS) (k + 1) le_rfl
  refine ⟨F, hF, hV, fun t ht => ?_⟩
  have hr : 0 < e / 2 := half_pos he
  have hsub : closedBall t (e / 2) ⊆ ball (0 : ℂ) (2 * e) := by
    intro u hu
    have hn := norm_add_le (u - t) t
    rw [sub_add_cancel, ← dist_eq_norm] at hn
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp hu])
  have hd : DiffContOnCl ℂ F (ball t (e / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hF.differentiableOn.mono hsub
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun u hu => (hV u (hsub (sphere_subset_closedBall hu))).2)
  exact hb.trans_eq (by field_simp [he.ne']; ring)

end TiltedIsing.Impl.RG
