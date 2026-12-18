-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import all TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioVariation
import Mathlib.Tactic

/-! # Variation of normalized C.3 reference increments at fixed quartics -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG Metric Set

/-- The prescribed scalar and normalized increment have the same
weighted response to changing the scalar prefix. The estimate includes
the terminal normalization in the increment and retains the rate
of the ratio marks (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Restart_normalizedRatioVariation_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ r →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ j (q z z' : Fin (j + 1) → ℂ), ‖q‖ < 4 * e → ‖z‖ < C.ε₀ → ‖z'‖ < C.ε₀ →
          let S w := criticalComplexPrefixScalar D j (q, w)
          let B w := coefficientRgPrescribedReferencePrefixBeta D j (q, w)
          let X := K * e^2 * ∑ k : Fin (j+1), jetFlowDecay^(j-k.val) * ‖z' k - z k‖
          ‖S z' - S z‖ ≤ X ∧ ‖B z' - B z‖ ≤ X := by
  obtain ⟨rM,M,hrM,hM,hMarks⟩ := coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl C bounds hm
  obtain ⟨rA,hrA,hAnalytic⟩ := coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm
    (b := 1 / 96) (by norm_num) le_rfl
  refine ⟨min rM (rA/4), M, lt_min hrM (by positivity), hM, ?_⟩
  intro D e he her hlin hShell j q z z' hq hz hz' S B X
  have heA : 4 * e ≤ rA := by linarith [her.trans (min_le_right _ _)]
  have hRadius : C.ε₀ ≤ 1 / 96 :=
    (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds).trans (by norm_num)
  obtain ⟨hSa,hBa⟩ := hAnalytic D (4*e) (by positivity) heA hlin hShell j
  have hDom (w) (hw : w ∈ ball (0 : Fin (j+1) → ℂ) C.ε₀) :
      (q,w) ∈ ball 0 (4*e) ×ˢ ball 0 (1/96) :=
    ⟨mem_ball_zero_iff.mpr hq, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans_le hRadius)⟩
  have hMark (w) (hw : w ∈ ball (0 : Fin (j+1) → ℂ) C.ε₀) (k : Fin (j+1)) :=
    hMarks D e he (her.trans (min_le_left _ _)) hlin hShell j (q,w)
      ⟨mem_ball_zero_iff.mpr hq, hw⟩ k
  dsimp only [S, B, X]
  rw [Finset.mul_sum]
  constructor
  · simpa only [mul_assoc] using GMT17Printed.ratioDifference_le_sum_of_fderiv
      (criticalComplexPrefixScalar D j) q z z' (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz')
      (fun k => M * e^2 * jetFlowDecay^(j-k.val))
      (fun w hw => (hSa _ (hDom w hw)).differentiableAt)
      (fun w hw k => (hMark w hw k).1)
  · simpa only [mul_assoc] using GMT17Printed.ratioDifference_le_sum_of_fderiv
      (coefficientRgPrescribedReferencePrefixBeta D j) q z z'
      (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz')
      (fun k => M * e^2 * jetFlowDecay^(j-k.val))
      (fun w hw => (hBa _ (hDom w hw)).differentiableAt)
      (fun w hw k => (hMark w hw k).2)

end TiltedIsing.Impl.Reference
